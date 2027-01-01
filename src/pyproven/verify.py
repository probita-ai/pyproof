"""Runs functions symbolically, path by path, and asks Z3 to prove what they promise.

Anything this does not know is refused by raising Unsupported. Nothing is guessed.
"""

from __future__ import annotations

import ast
import builtins
from copy import deepcopy
from dataclasses import dataclass, replace
from contextlib import contextmanager
from collections.abc import Callable, Iterator, Mapping
from pathlib import Path
from typing import TYPE_CHECKING, Any

import z3

from .expressions import Expressions, Span
from .module import ERRORS, Failure, Function, Module, Report, Unsupported, argument, bound_names, contract_call, dotted, refuse
from .project import Files, load
from .types import BOOL, CHANGING, FLOAT, INT, KEYS, NONE, STR, Known, Type, changeable, choose, has_float, has_var, is_nothing, learn, make, part, payload, size, sort, swap, var_as_key
from .values import NOTHING, Frame, Heap, NeedsTracking, Ref, State, V, Value

if TYPE_CHECKING:
    from .ahead import Done

__all__ = ["check", "Module", "Report", "Failure"]
MAX_PATHS = 1000


@dataclass
class Exit:
    """One way a function can end."""

    facts: list[z3.BoolRef]
    # The result, and what is in everything it may change.
    values: list[z3.ExprRef]
    error: str | None
    abstract: bool


class InMessage(ast.NodeTransformer):
    """Puts a text that is not known where the message of one error writes out another one, which cannot fail."""

    def __init__(self, names: set[str], usable: Callable[[ast.AST, str], None]) -> None:
        self.names, self.usable = names, usable
        # One for each place, since `str(e)` and `repr(e)` are not the same.
        self.texts: list[str] = []

    def is_error(self, n: ast.AST) -> bool:
        return isinstance(n, ast.Name) and n.id in self.names

    def text(self, n: ast.expr) -> ast.expr:
        # Not a name that code can have.
        self.texts.append(f"the text of an error {len(self.texts)}")
        return ast.copy_location(ast.Name(self.texts[-1], ast.Load()), n)

    def visit_FormattedValue(self, n: ast.FormattedValue) -> ast.AST:
        if self.is_error(n.value) and n.format_spec is None:
            return ast.copy_location(ast.FormattedValue(self.text(n.value), -1, None), n)
        return self.generic_visit(n)

    def visit_Call(self, n: ast.Call) -> ast.AST:
        if isinstance(n.func, ast.Name) and n.func.id in ("str", "repr") and len(n.args) == 1 and not n.keywords and self.is_error(n.args[0]):
            self.usable(n, n.func.id)
            return self.text(n)
        return self.generic_visit(n)


class Run(Expressions):
    """One function."""

    def __init__(self, f: Function, report: Report, timeout: int, dry: bool = False) -> None:
        super().__init__(f, report, timeout, dry)
        self.paths = 0
        self.calls: set[Function] = set()
        # Those that are given to other functions, which take for granted that they always give an answer.
        self.passed: set[Function] = set()
        self.loops_end = True
        self.exits: list[Exit] = []
        # The `try` statements around the code being run, and the errors being handled.
        self.frames: list[Frame] = []
        self.handling: list[tuple[str, str | None]] = []
        self.catches = 0
        # What loops go through. It has no name of its own, but must be told apart like everything else.
        self.pinned: set[int] = set()
        self.declared: dict[str, Type] = {}
        self.wanted: dict[str, Type] = {}
        self.reassigned = {n for s in f.body for n in bound_names(s)} & set(f.params)
        for r in ast.walk(f.node):
            if isinstance(r, ast.Return) and r.value:
                pairs = [(r.value, f.ret)]
                if isinstance(r.value, ast.Tuple) and f.ret.kind == "tuple" and len(r.value.elts) == len(f.ret.args):
                    pairs = list(zip(r.value.elts, f.ret.args))
                for x, t in pairs:
                    if isinstance(x, ast.Name):
                        self.wanted.setdefault(x.id, t.args[0] if t.kind == "optional" else t)

    # ---- the function ----

    def go(self) -> Run:
        run = self
        try:
            try:
                run.run()
            except NeedsTracking:
                r = self.report
                r.goals, r.proved, r.failures = 0, 0, []
                run = Run(self.f, r, self.timeout, self.dry)
                run.tracking = True
                run.run()
        except (Unsupported, RecursionError) as e:
            refuse(self.report, e if isinstance(e, Unsupported) else Unsupported(self.f.node, "this function is too deeply nested"))
            self.report.failures = []
            run.new = False
        else:
            if self.report.failures:
                self.report.status = "not proved"
        return run

    def solver(self, st: State, timeout: int | None = None) -> z3.Solver:
        s = z3.Solver()
        s.set("timeout", min(timeout or self.timeout, self.timeout))
        s.add(*st.facts)
        return s

    def fail(self, at: ast.AST, kind: str, text: str, reason: str) -> None:
        self.report.goals += 1
        self.report.failures.append(Failure(getattr(at, "lineno", 0), kind, text, reason))

    def run(self) -> None:
        f = self.f
        self.compares |= any(map(var_as_key, [*f.params.values(), f.ret]))
        st = State({}, [])
        for name, t in f.params.items():
            e = self.fresh(name, t, st)
            st.env[name] = self.keep(t, e, st, True) if t.kind in CHANGING else V(t, e, changeable(t))
            self.declared[name] = t
        self.entry, self.entry_heap = dict(st.env), dict(st.heap)
        for x in f.requires:
            st.facts.append(self.contract(x, st))
        if f.requires and not self.dry and self.solver(st).check() == z3.unsat:
            self.fail(f.requires[0], "requires", " and ".join(ast.unparse(x) for x in f.requires), "contradiction")
            return
        self.throws = [(name, self.contract(x, st)) for name, x in f.raises]
        self.start = self.measure(f.decreases, st) if f.decreases else None
        st.old = self.entry_heap
        if self.starting:
            st.missing = frozenset(f.params[self.starting].fields)
        if f.ensures and (f.ret != NONE or f.modifies) and not self.dry:
            self.trivial(replace(st.fork(), missing=frozenset()))
        for kind, end in self.block(f.body, st):
            if kind != "next":
                raise Unsupported(f.node, f"`{kind}` outside a loop")
            if f.ret == NONE:
                self.leave(NOTHING, f.node.body[-1], end)
            elif f.ret.kind == "optional":
                self.leave(self.fit(NOTHING, f.ret, f.node, end), f.node.body[-1], end)
            else:
                self.prove("return", "every path returns a value", f.node, z3.BoolVal(False), end)

    def trivial(self, st: State) -> None:
        """A promise that holds for any result and any change says nothing."""
        for n in self.f.modifies:
            v = self.entry[n]
            assert isinstance(v, Ref)
            st.heap[v.id] = self.fresh(n, v.t, st)
        r = V(self.f.ret, self.fresh("result", self.f.ret, st)) if self.f.ret != NONE else NOTHING
        self.quiet += 1
        self.probing = True
        try:
            claim = z3.And(*[self.promise(x, r, self.entry, st) for x in self.f.ensures])
        finally:
            self.quiet -= 1
            self.probing = False
        s = self.solver(st)
        s.add(z3.Not(claim))
        if s.check() == z3.unsat:
            self.fail(self.f.ensures[0], "ensures", " and ".join(ast.unparse(x.body) for x in self.f.ensures), "trivial")

    def contract(self, x: ast.expr, st: State) -> z3.BoolRef:
        self.pure += 1
        try:
            return self.truth(x, st)
        finally:
            self.pure -= 1

    def as_python(self, x: ast.expr, st: State) -> None:
        """Python works an invariant out each time round. Whether it holds then does not matter, but it must not fail."""
        self.running = True
        try:
            self.contract(x, st.fork())
        finally:
            self.running = False

    def measure(self, x: ast.expr, st: State) -> z3.ArithRef:
        # Python works this out as well, so old(...), which is not the old value then, has no place in it.
        old, st.old = st.old, None
        self.pure += 1
        try:
            return self.plain(x, INT, st)
        finally:
            self.pure -= 1
            st.old = old

    @contextmanager
    def silently(self) -> Iterator[None]:
        self.quiet += 1
        try:
            yield
        finally:
            self.quiet -= 1

    def promise(self, x: ast.Lambda, result: Value, params: dict[str, Value], st: State) -> z3.BoolRef:
        env = st.env
        st.env = {**params, **{a.arg: result for a in x.args.args}}
        try:
            if isinstance(x.body, ast.Lambda) and result.t.kind == "call":
                return self.for_all(x.body, result, st)
            return self.contract(x.body, st)
        finally:
            st.env = env

    def for_all(self, x: ast.Lambda, f: Value, st: State) -> z3.BoolRef:
        """`lambda f: lambda x: f(x) > x` promises this of a returned function for every value."""
        names = [a.arg for a in x.args.args]
        xs = [z3.Const(self.names(n), sort(t)) for n, t in zip(names, f.t.args)]
        st.env = st.env | {n: V(t, v) for n, t, v in zip(names, f.t.args, xs)}
        start = len(st.facts)
        claim = self.contract(x.body, st)
        if self.quiet:
            # Reading it cannot fail, whichever values it is about.
            st.facts[start:] = [z3.ForAll(xs, y) for y in st.facts[start:]]
        e = self.look(f, st)
        return z3.ForAll(xs, claim, patterns=[z3.Select(e, *xs)] if z3.is_const(e) else [])

    def ended(self, st: State, v: Value | None, error: str | None = None) -> None:
        for n in self.f.modifies:
            if isinstance(w := self.entry[n], Ref) and w.t.kind == "object":
                self.touched |= {(n, i) for i in self.apart_in(w.t, self.entry_heap[w.id], st.heap[w.id])}
        changed = [st.heap[w.id] for n in self.f.modifies if isinstance(w := self.entry[n], Ref)]
        self.exits.append(Exit(list(st.facts), ([] if v is None or v.t == NONE else [self.look(v, st)]) + changed, error, st.abstract))

    def apart_in(self, t: Type, a: z3.ExprRef, b: z3.ExprRef) -> list[int]:
        """The fields that may not be the same."""
        return [i for i in range(len(t.args)) if not part(t, a, i).eq(part(t, b, i))]

    def partly(self, name: str, t: Type, now: z3.ExprRef, fields: set[int], st: State) -> z3.ExprRef:
        """An object with anything at all in some of its fields."""
        return make(t, *[self.fresh(f"{name}.{f}", a, st) if i in fields else part(t, now, i) for i, (f, a) in enumerate(zip(t.fields, t.args))])

    def leave(self, v: Value, at: ast.AST, st: State) -> None:
        if late := st.missing & set(self.f.sets):
            if self.solver(st, 1000).check() == z3.unsat:
                # Nothing ever gets here.
                return
            raise Unsupported(at, f"`{self.starting}.{min(late)}` may have no value when `__init__` ends")
        self.ended(st, v)
        if isinstance(v, Ref):
            self.returned = [v.id]
        if changeable(v.t):
            self.new &= not self.foreign & set(self.returned) and len(set(self.returned)) == len(self.returned)
        for name, when in self.throws:
            self.prove("raises", f"it only returns if it should not raise {name}", at, z3.Not(when), st)
        self.result = None if v.t == NONE else (v.t, self.look(v, st))
        for x in self.f.ensures:
            self.prove("ensures", ast.unparse(x.body), x, self.promise(x, v, self.entry, st), st)
        self.result = None

    # ---- statements ----

    def block(self, body: list[ast.stmt], st: State) -> list[tuple[str, State]]:
        live, done = [st], []
        for s in body:
            following = []
            for x in live:
                for kind, y in self.statement(s, x):
                    (following if kind == "next" else done).append((kind, y))
            live = [y for _, y in following]
            if len(live) + len(done) > MAX_PATHS:
                raise Unsupported(s, "too many paths through this function; split it into smaller ones")
        return done + [("next", x) for x in live]

    def statement(self, s: ast.stmt, st: State) -> list[tuple[str, State]]:
        self.paths += 1
        self.views = 0
        if self.paths > 50 * MAX_PATHS:
            raise Unsupported(s, "too many paths through this function; split it into smaller ones")
        match s:
            case ast.Pass() | ast.Expr(value=ast.Constant(value=str())):
                pass
            case ast.Expr(value=ast.Await(value=x)) if self.from_asyncio(x, "gather", st):
                self.code(s, "wait for anything")
                self.gathered(s.value, st)
            case ast.Expr(value=ast.Call() | ast.Await()):
                self.dropped = s.value
                self.ev(s.value, st)
            case ast.Assign(targets=[target]):
                self.assign(target, s.value, st)
            case ast.AnnAssign(target=ast.Name(id=name)):
                t = self.m.parameter(s, self.f.names, s.annotation)
                self.compares |= var_as_key(t)
                if self.declared.setdefault(name, t) != t:
                    raise Unsupported(s, f"`{name}` is given two types")
                if s.value is not None:
                    self.assign(s.target, s.value, st)
            case ast.AnnAssign(target=ast.Attribute()):
                if (found := self.kind_at(s.target, st)) != self.m.parameter(s, self.f.names, s.annotation):
                    raise Unsupported(s, f"this is not the type of that field, which is {found}" if found else f"this has no field `{s.target.attr}` that is known here")
                if s.value is not None:
                    self.assign(s.target, s.value, st)
            case ast.AugAssign():
                self.change(s, st)
            case ast.Delete(targets=[ast.Subscript(value=ast.Subscript() | ast.Attribute()) as target]):
                with self.within(target.value, s, st) as inner:
                    self.leave_out(inner, target, s, st)
            case ast.Delete(targets=[ast.Subscript() as target]):
                self.leave_out(self.ev(target.value, st), target, s, st)
            case ast.Assert():
                before, ends = dict(st.heap), len(self.exits) + self.catches
                test = self.truth(s.test, st)
                if len(self.exits) + self.catches > ends:
                    raise Unsupported(s, "this assert can end in an error that the function promises or handles, which `python -O` would leave out; make the call before it")
                if any(not st.heap[i].eq(e) for i, e in before.items()):
                    raise Unsupported(s, "this assert changes something, which `python -O` would leave out; do that before it")
                self.prove("assert", ast.unparse(s.test), s, test, st)
                if s.msg and not isinstance(s.msg, ast.Constant):
                    raise Unsupported(s.msg, "the message must be plain text")
            case ast.Return():
                self.give_back(s, st)
                return []
            case ast.Raise():
                self.throw(s, st)
                return []
            case ast.If():
                test = self.truth(s.test, st)
                return self.block(s.body, st.fork(test)) + self.block(s.orelse, st.fork(z3.Not(test)))
            case ast.While() | ast.For():
                return self.loop(s, st)
            case ast.FunctionDef():
                self.as_lambda(s)
                # Python looks at the types here, also if the function is never used.
                for said in [*(p.annotation for p in s.args.args), s.returns]:
                    if said:
                        self.m.parameter(s, self.f.names, said)
                st.inner |= {s.name}
            case ast.Try():
                return self.attempted(s, st)
            case ast.Match():
                return self.matched(s, st)
            case ast.With():
                return self.entered(s, st)
            case ast.Break():
                return [("break", st)]
            case ast.Continue():
                return [("continue", st)]
            case _:
                raise Unsupported(s, f"{type(s).__name__} is not supported yet: {ast.unparse(s).splitlines()[0]}")
        return [("next", st)]

    def leave_out(self, v: Value, target: ast.Subscript, s: ast.AST, st: State) -> None:
        if not isinstance(v, Ref) or v.t.kind != "dict":
            raise Unsupported(s, "only a key of a dict can be deleted")
        k = self.plain(target.slice, v.t.args[0], st)
        now = self.look(v, st)
        self.prove("key", f"{ast.unparse(target.slice)} is in {ast.unparse(target.value)}", s, part(v.t, now, 0)[k], st)
        self.write(v, self.without_key(v.t, now, k), s, st)

    def give_back(self, s: ast.Return, st: State) -> None:
        ret, self.returned, self.packed = self.f.ret, [], []
        if s.value is None:
            v: Value = NOTHING
        else:
            self.returning = True
            try:
                v = self.ev(s.value, st, ret) if ret.kind != "call" else self.handed(s.value, ret, st)
            finally:
                self.returning = False
            if any(not st.heap[i].eq(x) for i, x in self.packed):
                raise Unsupported(s, "this changes a list, dict or set that it also returns; do that before the return")
            # Where a list of values is written out, each of them was looked at. Anything else may come from elsewhere.
            if isinstance(v, V) and v.inner and not isinstance(s.value, (ast.Tuple, ast.List, ast.Set, ast.Dict)):
                self.new = False
        if (v.t == NONE) != (ret == NONE) and ret.kind != "optional":
            raise Unsupported(s, f"this returns {v.t}, but the function says {ret}")
        if ret.kind == "optional" and changeable(ret):
            self.new = False
        if ret != NONE:
            before, self.returning = self.returning, True
            try:
                v = self.fit(v, ret, s.value or s, st)
            finally:
                self.returning = before
        if isinstance(v, V) and v.inner:
            self.packed += st.heap.items()
        self.give(v, s, st, list(self.returned), list(self.packed))

    def handed(self, x: ast.expr, want: Type, st: State) -> Value:
        """A function as a result. It is used after this one has ended, so what it looks at must stay as it is."""
        self.returning = False
        made = isinstance(x, ast.Lambda) or (isinstance(x, ast.Name) and x.id in st.inner)
        if made and any(frame.final for frame in self.frames):
            raise Unsupported(x, "`finally` could still change what this function looks at; return it after the try")
        return self.function(x, want, {t: t for t in self.variables(want)}, self.f.name, self.f, st, stays=True)

    def give(self, v: Value, s: ast.Return, st: State, returned: list[int], packed: list[tuple[int, z3.ExprRef]]) -> None:
        """Leave the function, by way of the `finally` around this if there is one."""
        if self.finally_first(lambda x: self.give(v, s, x, returned, packed), "", st, s):
            return
        if any(not st.heap[i].eq(x) for i, x in packed):
            raise Unsupported(s, "a list, dict or set in what this returns is changed before the function ends; return a copy")
        self.returned = returned
        self.leave(v, s, st)

    def finally_first(self, then: Callable[[State], None], error: str, st: State, at: ast.AST) -> bool:
        """Whether a `finally` is run before this. It then goes on with `then`."""
        frame = next((f for f in reversed(self.frames) if f.final), None)
        if frame:
            self.hold(frame, then, error, st, at)
        return frame is not None

    def hold(self, frame: Frame, then: int | Callable[[State], None], error: str, st: State, at: ast.AST) -> None:
        self.catches += 1
        # This also ends the handlers it comes from, and with them the names they gave to their errors.
        for _, name in self.handling[frame.depth :]:
            if name:
                st.env.pop(name, None)
                st.errors -= {name}
        # Leave out what cannot happen, which is most of it.
        if self.solver(st, 1000).check() != z3.unsat:
            frame.found.append((then, error, st))
        if len(frame.found) > MAX_PATHS:
            raise Unsupported(at, "too many ways out of this `try`; split it into smaller functions")

    def attempted(self, s: ast.Try, st: State) -> list[tuple[str, State]]:
        if not s.finalbody:
            return self.handled(s, st)
        for x in s.finalbody:
            for n in ast.walk(x):
                if isinstance(n, ast.Return) or (isinstance(n, ast.Raise) and n.exc is None):
                    raise Unsupported(n, f"`{'return' if isinstance(n, ast.Return) else 'raise'}` in `finally` can hide an error, so it is not supported there")
        frame = Frame([], len(self.handling), final=True)
        self.frames.append(frame)
        try:
            ends = self.handled(s, st)
        finally:
            self.frames.pop()
        out: list[tuple[str, State]] = []
        for kind, x in ends:
            out += [(kind, y) for y in self.finish(s, x)]
        for then, _, x in frame.found:
            assert not isinstance(then, int)
            for y in self.finish(s, x):
                then(y)
        return out

    def finish(self, s: ast.Try, st: State) -> list[State]:
        ends = self.block(s.finalbody, st)
        if any(kind != "next" for kind, _ in ends):
            raise Unsupported(s, "`break` and `continue` in `finally` can hide an error, so they are not supported there")
        return [x for _, x in ends]

    def handled(self, s: ast.Try, st: State) -> list[tuple[str, State]]:
        handlers = []
        for h in s.handlers:
            names = h.type.elts if isinstance(h.type, ast.Tuple) else [h.type]
            for n in names:
                if not isinstance(n, ast.Name) or n.id not in ERRORS:
                    raise Unsupported(h, "name the built-in errors to handle, as in `except KeyError:`")
                self.m.error(h, n.id, self.f)
            handlers.append([n.id for n in names if isinstance(n, ast.Name)])
        frame = Frame(handlers, len(self.handling))
        self.frames.append(frame)
        try:
            ends = self.block(s.body, st)
        finally:
            self.frames.pop()
        # Errors in `else` and in the handlers are not for this `try`.
        out: list[tuple[str, State]] = []
        for kind, x in ends:
            out += self.block(s.orelse, x) if kind == "next" else [(kind, x)]
        for i, error, x in frame.found:
            assert isinstance(i, int)
            name = s.handlers[i].name
            self.handling.append((error, name))
            if name:
                x.env.pop(name, None)
                x.errors |= {name}
            try:
                ends = self.block(s.handlers[i].body, x)
            finally:
                self.handling.pop()
            for _, y in ends:
                # Python takes the name away at the end.
                if name:
                    y.env.pop(name, None)
                    y.errors -= {name}
            out += ends
        return out

    # ---- functions in this one ----

    def as_lambda(self, s: ast.FunctionDef) -> ast.Lambda:
        """`def add(x: int) -> int: return x + n` as a lambda. It sees the variables around it as they are when it is used."""
        if s not in self.f.node.body or sum(n == s.name for x in self.f.body for n in bound_names(x)) != 1 or s.name in self.f.params:
            raise Unsupported(s, f"a function inside another one must be at its top level, with a name of its own: {s.name}")
        body = [x for i, x in enumerate(s.body) if i or not (isinstance(x, ast.Expr) and isinstance(x.value, ast.Constant))]
        a = s.args
        if s.decorator_list or getattr(s, "type_params", None) or a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs or a.defaults or len(body) != 1 or not isinstance(body[0], ast.Return) or not body[0].value:
            raise Unsupported(s, f"a function inside another one can only have a `return` in it, and plain parameters: {s.name}")
        return ast.copy_location(ast.Lambda(a, body[0].value), s)

    def says(self, s: ast.FunctionDef) -> Type:
        return Type("call", tuple(self.m.type(x, s, self.f.names) for x in [*(p.annotation for p in s.args.args), s.returns]))

    # ---- match ----

    def matched(self, s: ast.Match, st: State) -> list[tuple[str, State]]:
        v = self.ev(s.subject, st)
        if isinstance(v, V):
            # A part that gets a name still belongs to the whole, which can have a name as well.
            v = V(v.t, v.e, changeable(v.t))
        return self.cases(s.cases, v, st)

    def cases(self, cases: list[ast.match_case], v: Value, st: State) -> list[tuple[str, State]]:
        if not cases:
            return [("next", st)]
        c, *left = cases
        names: dict[str, tuple[Value, ast.AST]] = {}
        fits = z3.simplify(self.fits(c.pattern, v, names, st))
        if z3.is_false(fits):
            return self.cases(left, v, st)
        if names.keys() != set(bound_names(c.pattern)):
            raise Unsupported(c.pattern, f"what the names in this pattern stand for is not clear: {ast.unparse(c.pattern)}")
        inside, missed = st.fork(fits), [] if z3.is_true(fits) else [st.fork(z3.Not(fits))]
        # Python gives the names their values before it looks at the `if`, and leaves them when that is false.
        for name, (x, at) in names.items():
            self.bind(name, x, at, inside)
        if c.guard:
            before = dict(inside.heap)
            test = self.truth(c.guard, inside)
            if any(not inside.heap[i].eq(e) for i, e in before.items()):
                raise Unsupported(c.guard, f"this changes something while the cases are being tried; do that before the match: {ast.unparse(c.guard)}")
            missed.append(inside.fork(z3.Not(test)))
            inside = inside.fork(test)
        out = self.block(c.body, inside)
        for x in missed:
            # Leave out what cannot happen, since each `if` is another way to get to the next case.
            if len(missed) == 1 or self.solver(x, 1000).check() != z3.unsat:
                out += self.cases(left, v, x)
            if len(out) > MAX_PATHS:
                raise Unsupported(c.pattern, "too many paths through this function; split it into smaller ones")
        return out

    def fits(self, p: ast.pattern, v: Value, names: dict[str, tuple[Value, ast.AST]], st: State) -> z3.BoolRef:
        """Whether a value is like this pattern. Fills in what the names in it stand for then."""
        no, yes, what = z3.BoolVal(False), z3.BoolVal(True), ast.unparse(p)
        if isinstance(p, ast.MatchAs) and p.pattern is None:
            if p.name:
                names[p.name] = v, p
            return yes
        if isinstance(p, ast.MatchOr):
            return self.one_of(p, v, names, st)
        if v.t.kind == "var" or (v.t.kind == "optional" and v.t.args[0].kind == "var"):
            raise Unsupported(p, f"a value of any type can only be given a name or `_` in a case: {what}")
        if isinstance(p, ast.MatchAs) and p.pattern and p.name and takes_none(p.pattern):
            names[p.name] = v, p
            return self.fits(p.pattern, v, names, st)
        if v.t.kind == "optional" and not (isinstance(p, ast.MatchSingleton) and p.value is None):
            e = self.look(v, st)
            inner = V(v.t.args[0], payload(v.t, e), changeable(v.t))
            return z3.And(z3.Not(is_nothing(v.t, e)), self.fits(p, inner, names, st))
        match p:
            case ast.MatchAs(pattern=x, name=name) if x and name:
                names[name] = v, p
                return self.fits(x, v, names, st)
            case ast.MatchSingleton(value=None):
                return is_nothing(v.t, self.look(v, st)) if v.t.kind == "optional" else z3.BoolVal(v.t == NONE)
            case ast.MatchSingleton(value=b):
                if v.t == INT:
                    raise Unsupported(p, f"an int can be {b} in Python, so this is not clear; compare with a number")
                return no if v.t != BOOL else self.look(v, st) if b else z3.Not(self.look(v, st))
            case ast.MatchValue(value=ast.Constant() | ast.UnaryOp(operand=ast.Constant())):
                w = self.ev(p.value, st)
                if v.t == w.t or (v.t == FLOAT and w.t == INT):
                    return self.equal(v, w, p, st)
                if {v.t, w.t} <= {INT, FLOAT, BOOL}:
                    raise Unsupported(p, f"this compares a {v.t} with a {w.t}: {what}")
                return no
            case ast.MatchSequence(patterns=ps):
                return self.in_a_row(ps, v, names, st) if v.t.kind in ("list", "tuple") else no
            case ast.MatchClass(cls=cls, patterns=ps, kwd_attrs=attrs, kwd_patterns=ks):
                name = dotted(cls) or ""
                if name.split(".")[0] in self.local:
                    raise Unsupported(p, f"`{name}` is a variable here")
                if t := self.m.records.get(name):
                    if v.t.fields and v.t.key != t.key:
                        raise Unsupported(p, f"whether a {v.t} is a {t} is not known here: {what}")
                    if ps and not t.alike:
                        raise Unsupported(p, f"{t} is not a dataclass, so its fields need their names here: {what}")
                    if len(ps) > len(t.fields):
                        raise Unsupported(p, f"{t} has only {len(t.fields)} fields: {what}")
                    given = [*zip(t.fields, ps), *zip(attrs, ks)]
                    if bad := next((f for f, _ in given if f not in t.fields), None):
                        raise Unsupported(p, f"{t} has no field `{bad}` that is known here")
                    if twice := set(t.fields[: len(ps)]) & set(attrs):
                        raise Unsupported(p, f"`{min(twice)}` is there twice, by its place and by its name: {what}")
                    if not v.t.fields:
                        return no
                    t = v.t
                    now = self.look(v, st)
                    return z3.And(yes, *[self.fits(x, V(a, part(t, now, i), changeable(a)), names, st) for f, x in given for i, a in [(t.fields.index(f), t.args[t.fields.index(f)])]])
                if name in ("int", "bool", "str", "float", "list", "dict", "set", "tuple") and len(ps) < 2 and not ks:
                    self.builtin(p, name, st)
                    if v.t == INT and name == "bool":
                        raise Unsupported(p, "an int can be True or False in Python, so this is not clear")
                    if v.t.kind != name and not (v.t == BOOL and name == "int"):
                        return no
                    return self.fits(ps[0], v, names, st) if ps else yes
        raise Unsupported(p, f"this pattern is not supported: {what}")

    def one_of(self, p: ast.MatchOr, v: Value, names: dict[str, tuple[Value, ast.AST]], st: State) -> z3.BoolRef:
        """`case a | b`. Both give values to the same names, and the first one that fits counts."""
        ways = []
        for x in p.patterns:
            own: dict[str, tuple[Value, ast.AST]] = {}
            # One that never fits leaves out names, and does not matter.
            if not z3.is_false(way := z3.simplify(self.fits(x, v, own, st))):
                ways.append((way, own))
        if not ways:
            return z3.BoolVal(False)
        last = ways[-1][1]
        for name in last:
            value = last[name][0]
            for c, own in reversed(ways[:-1]):
                other = own[name][0]
                if other.t != value.t or changeable(value.t):
                    raise Unsupported(p, f"`{name}` is not of one plain type in all of these; write a case for each: {ast.unparse(p)}")
                value = V(value.t, choose(c, value.t, self.look(other, st), self.look(value, st)))
            names[name] = value, p
        return z3.Or(*[c for c, _ in ways])

    def in_a_row(self, ps: list[ast.pattern], v: Value, names: dict[str, tuple[Value, ast.AST]], st: State) -> z3.BoolRef:
        """`case [first, *rest]`, for a list or a tuple."""
        star = next((i for i, x in enumerate(ps) if isinstance(x, ast.MatchStar)), None)
        now, least = self.look(v, st), len(ps) - (star is not None)
        n = z3.IntVal(len(v.t.args)) if v.t.kind == "tuple" else size(v.t, now)
        enough = z3.simplify(n == least if star is None else n >= least)
        if z3.is_false(enough):
            return enough
        out = [enough]
        for i, x in enumerate(ps):
            if isinstance(x, ast.MatchStar):
                if x.name is None:
                    continue
                if v.t.kind == "tuple":
                    raise Unsupported(x, f"a part of a tuple becomes a list here; give each item a name of its own: {ast.unparse(x)}")
                names[x.name] = V(v.t, self.lined(v.t, n - least, lambda j, i=i: part(v.t, now, 0)[j + i]), changeable(v.t.args[0])), x  # type: ignore[misc]
                continue
            from_end = star is not None and i > star
            if v.t.kind == "tuple":
                k = len(v.t.args) - (len(ps) - i) if from_end else i
                item = V(v.t.args[k], part(v.t, now, k), changeable(v.t.args[k]))
            else:
                item = self.item(v.t, now, n - (len(ps) - i) if from_end else z3.IntVal(i))
            out.append(self.fits(x, item, names, st))
        return z3.And(*out)

    # ---- with ----

    def entered(self, s: ast.With, st: State) -> list[tuple[str, State]]:
        """`with`, as what it stands for: `__enter__`, the body, and `__exit__` however the body is left."""
        item, *more = s.items
        x = item.context_expr
        body = [ast.copy_location(ast.With(more, s.body), s)] if more else s.body
        if self.imported(x, "contextlib", "suppress", st):
            assert isinstance(x, ast.Call)
            if item.optional_vars or x.keywords or not all(isinstance(a, ast.Name) for a in x.args):
                raise Unsupported(s, "suppress(...) takes built-in errors, as in `with suppress(KeyError):`")
            if not x.args:
                return self.block(body, st)
            caught = ast.ExceptHandler(ast.Tuple(list(x.args), ast.Load()), None, [ast.Pass()])
            return self.handled(self.placed_at(ast.Try(body, [caught], [], []), s), st)
        v = self.ev(x, st)
        if not v.t.fields:
            raise Unsupported(s, f"`with` needs suppress(...) from contextlib, or an object of a class that has `__enter__` and `__exit__` with contracts: {ast.unparse(x)}")
        # Not a name that code can have. The object stays the same one, whatever happens to the name it has.
        name = f"the object of line {x.lineno}:{x.col_offset}"
        # One in a field is changed in its place, as long as the body leaves that field alone.
        here = isinstance(v, V) and v.inner and self.tracking and isinstance(x, ast.Attribute) and (whole := dotted(x)) is not None
        if here:
            first, *rest = whole.split(".")
            if first in bound_names(s) or any(isinstance(n, ast.Attribute) and isinstance(n.ctx, ast.Store) and n.attr in rest for n in ast.walk(s)):
                raise Unsupported(s, f"`{whole}` is given another value inside this `with`")
            self.views = 0
        else:
            st.env[name] = self.named(v, x, st)
        enter, leave = (self.placed_at(ast.Call(ast.Attribute(deepcopy(x) if here else ast.Name(name, ast.Load()), m, ast.Load()), [], []), x) for m in ("__enter__", "__exit__"))
        self.own_calls = self.own_calls | {leave}
        # Python looks for both before it starts.
        if isinstance(why := self.own(v.t, "__exit__"), str):
            raise Unsupported(s, why)
        if not item.optional_vars:
            self.dropped = enter
        r = self.ev(enter, st)
        if item.optional_vars:
            if r.t == NONE:
                raise Unsupported(s, f"`__enter__` of {v.t} returns nothing, so leave out `as {ast.unparse(item.optional_vars)}`")
            if not isinstance(item.optional_vars, ast.Name):
                raise Unsupported(s, f"only a name can be given here: {ast.unparse(item.optional_vars)}")
            self.bind(item.optional_vars.id, r, x, st)
        if here:
            self.stays[leave] = self.look(self.ev(x, st), st)
            self.views = 0
        ends = self.attempted(self.placed_at(ast.Try(body, [], [], [ast.Expr(leave)]), s), st)
        for _, y in ends:
            y.env.pop(name, None)
        return ends

    def placed_at(self, new: Any, at: ast.AST) -> Any:
        """New code in the place of what it stands for."""
        for n in ast.walk(new):
            if "lineno" in n._attributes and not hasattr(n, "lineno"):
                ast.copy_location(n, at)
        return new

    def handles(self, error: str) -> bool:
        return any(issubclass(getattr(builtins, error), getattr(builtins, n)) for frame in self.frames for names in frame.handlers for n in names)

    def caught(self, error: str, st: State, at: ast.AST) -> bool:
        final: Frame | None = None
        for frame in reversed(self.frames):
            if frame.final:
                final = final or frame
            for i, names in enumerate(frame.handlers):
                if any(issubclass(getattr(builtins, error), getattr(builtins, n)) for n in names):
                    if final:
                        self.hold(final, lambda x: self.caught(error, x, at) and None, error, st, at)
                    else:
                        self.hold(frame, i, error, st, at)
                    return True
        return False

    def throw(self, s: ast.Raise, st: State) -> None:
        x = s.exc
        named = st.errors - st.env.keys()
        if s.cause and not (isinstance(s.cause, ast.Constant) and s.cause.value is None) and not (isinstance(s.cause, ast.Name) and s.cause.id in named):
            raise Unsupported(s, f"this is not supported: {ast.unparse(s)}")
        if x is None:
            if not self.handling:
                raise Unsupported(s, "there is no error to raise again here")
            error = self.handling[-1][0]
        else:
            name = x.func if isinstance(x, ast.Call) else x
            if not isinstance(name, ast.Name):
                raise Unsupported(s, f"this is not supported: {ast.unparse(s)}")
            if name.id in named:
                raise Unsupported(s, "write `raise` on its own to raise the same error again")
            if name.id not in ERRORS:
                raise Unsupported(s, f"only built-in errors can be raised: {name.id}")
            error = name.id
            self.m.error(s, error, self.f)
            if isinstance(x, ast.Call):
                if x.keywords:
                    raise Unsupported(s, f"this is not supported: {ast.unparse(s)}")
                for a in x.args:
                    if isinstance(a, ast.Name) and a.id in named:
                        continue
                    message = InMessage(named, lambda n, f: self.builtin(n, f, st))
                    a = message.visit(deepcopy(a))
                    for t in message.texts:
                        st.env[t] = V(STR, self.fresh("text", STR, st))
                    self.ev(a, st)
                    for t in message.texts:
                        del st.env[t]
        if self.caught(error, st, s):
            return
        whens = [when for n, when in self.throws if n == error]
        if not whens:
            raise Unsupported(s, f"say when this happens, at the top of the function: raises({error}, ...)")
        self.prove("raises", f"{error} is only raised when it should be", s, z3.And(z3.Or(*whens), *[z3.Not(when) for n, when in self.throws if n != error]), st)
        self.escape(error, st, s)

    def escape(self, error: str, st: State, at: ast.AST) -> None:
        """An error leaves the function."""
        if not self.finally_first(lambda x: self.escape(error, x, at), error, st, at):
            self.ended(st, None, error)

    def assign(self, target: ast.expr, value: ast.expr, st: State) -> None:
        if isinstance(target, ast.Name):
            known = self.declared.get(target.id) or (st.env[target.id].t if target.id in st.env else self.wanted.get(target.id))
            self.bind(target.id, self.ev(value, st, known), value, st)
        elif isinstance(target, ast.Tuple) and all(isinstance(t, (ast.Name, ast.Subscript, ast.Attribute)) for t in target.elts):
            if isinstance(value, ast.Tuple) and len(value.elts) == len(target.elts):
                vs = [self.ev(x, st, self.declared.get(t.id) or self.wanted.get(t.id) if isinstance(t, ast.Name) else None) for x, t in zip(value.elts, target.elts)]
            elif isinstance(value, ast.Await) and self.from_asyncio(value.value, "gather", st):
                self.code(value, "wait for anything")
                vs = self.gathered(value, st)
                if len(vs) != len(target.elts) or any(v.t == NONE for v in vs):
                    raise Unsupported(target, f"this does not take apart into {len(target.elts)} values: {ast.unparse(value)}")
            else:
                v = self.ev(value, st)
                if v.t.kind != "tuple" or len(v.t.args) != len(target.elts):
                    raise Unsupported(target, f"this does not take apart into {len(target.elts)} values: {ast.unparse(value)}")
                shared = not isinstance(value, ast.Call) or (isinstance(v, V) and v.inner)
                vs = [V(t, part(v.t, self.look(v, st), i), shared and changeable(t)) for i, t in enumerate(v.t.args)]
            for t, v in zip(target.elts, vs):
                self.store(t, v, value, st)
        elif isinstance(target, (ast.Subscript, ast.Attribute)):
            self.store(target, self.ev(value, st, self.kind_at(target, st)), value, st)
        else:
            raise Unsupported(target, f"this cannot be given a value: {ast.unparse(target)}")

    def bind(self, name: str, v: Value, at: ast.AST, st: State) -> None:
        if name in self.declared:
            v = self.fit(v, self.declared[name], at, st)
        if v.t == NONE:
            raise Unsupported(at, f"give `{name}` a type first, as in `{name}: int | None = None`" if isinstance(at, ast.Constant) else "this has no value")
        st.env[name] = self.named(v, at, st)

    def store(self, target: ast.expr, v: Value, at: ast.AST, st: State) -> None:
        if isinstance(target, ast.Name):
            return self.bind(target.id, v, at, st)
        assert isinstance(target, (ast.Subscript, ast.Attribute))
        # The value has been worked out, and is not a part of anything that can change.
        self.views = 0
        if isinstance(target.value, (ast.Subscript, ast.Attribute)):
            with self.within(target.value, target, st) as inner:
                self.put(inner, target, v, at, st)
        else:
            self.put(self.holder(target, st, False) if isinstance(target, ast.Attribute) else self.ev(target.value, st), target, v, at, st)

    def replaced(self, c: Ref, field: int | None, t: Type) -> None:
        """Another list or object is put in here. It may be equal to the one before, but it is not the same one, which
        matters to callers that are about to change that."""
        i = c.id
        if changeable(t):
            self.swapped.add(i)
        while i in self.part_of:
            i, field = self.part_of[i], self.part_in[i]
        if changeable(t) and field is not None:
            self.touched |= {(n, field) for n in self.f.modifies if isinstance(w := self.entry[n], Ref) and w.id == i}

    def put(self, c: Value, target: ast.Subscript | ast.Attribute, v: Value, at: ast.AST, st: State) -> None:
        if isinstance(target, ast.Attribute):
            if not isinstance(c, Ref) or c.t.kind != "object" or target.attr not in c.t.fields:
                raise Unsupported(target, f"this cannot be changed here: {ast.unparse(target)}")
            i = c.t.fields.index(target.attr)
            new = self.placed(self.fit(v, c.t.args[i], at, st), at, st)
            self.replaced(c, i, c.t.args[i])
            self.write(c, self.rebuilt(self.look(c, st), [(c.t, i)], new.e), target, st)
            if self.unfinished(c, st):
                st.missing -= {target.attr}
            return
        if not isinstance(c, Ref) or c.t.kind not in ("list", "dict") or isinstance(target.slice, ast.Slice):
            raise Unsupported(target, f"this cannot be changed here: {ast.unparse(target)}")
        x = self.placed(self.fit(v, c.t.args[-1], at, st), at, st)
        self.replaced(c, None, c.t.args[-1])
        if c.t.kind == "dict":
            k = self.plain(target.slice, c.t.args[0], st)
            self.write(c, self.with_key(c.t, self.look(c, st), k, x.e), target, st)
            return
        i = self.plain(target.slice, INT, st)
        now = self.look(c, st)
        i = self.place(target, i, c.t, size(c.t, now), st)
        self.write(c, make(c.t, z3.Store(part(c.t, now, 0), i, x.e), size(c.t, now)), target, st)

    def change(self, s: ast.AugAssign, st: State) -> None:
        if isinstance(s.target, ast.Name):
            read = ast.copy_location(ast.Name(s.target.id, ast.Load()), s)
            v = self.ev(read, st)
            if v.t.kind == "optional" and changeable(v.t):
                raise Unsupported(s, f"this may change a list that something else has too: {ast.unparse(s)}")
            if v.t.kind in CHANGING:
                # `xs += ys` changes the list itself.
                if v.t.kind != "list" or not isinstance(v, Ref) or not isinstance(s.op, ast.Add):
                    raise Unsupported(s, f"this is not supported on {v.t}: {ast.unparse(s)}")
                return self.extend(v, s.value, s, st)
            e = ast.copy_location(ast.BinOp(read, s.op, s.value), s)
            return self.bind(s.target.id, self.operate(e, v, self.ev(s.value, st, v.t), st), s, st)
        if isinstance(s.target, ast.Attribute) or not isinstance(s.target.slice, ast.Slice):
            # The list and the place are worked out once, so neither may do anything else.
            self.once(s.target, s)
            read = ast.copy_location(ast.Attribute(s.target.value, s.target.attr, ast.Load()) if isinstance(s.target, ast.Attribute) else ast.Subscript(s.target.value, s.target.slice, ast.Load()), s)
            v = self.ev(read, st)
            if changeable(v.t):
                if v.t.kind != "list" or not isinstance(s.op, ast.Add):
                    raise Unsupported(s, f"this is not supported: {ast.unparse(s)}")
                # `grid[i] += ys` changes the inner list itself.
                self.views = 0
                with self.within(s.target, s, st) as inner:
                    return self.extend(inner, s.value, s, st)
            e = ast.copy_location(ast.BinOp(read, s.op, s.value), s)
            before = dict(st.heap)
            new = self.operate(e, v, self.ev(s.value, st, v.t), st)
            if any(not st.heap[i].eq(x) for i, x in before.items()):
                raise Unsupported(s, "the value changes something as well; work it out first")
            return self.store(s.target, new, s.value, st)
        raise Unsupported(s, f"this is not supported: {ast.unparse(s)}")

    # ---- loops ----

    def loop(self, s: ast.While | ast.For, st: State) -> list[tuple[str, State]]:
        if s.orelse:
            raise Unsupported(s, "`else` on a loop is not supported")
        r = self.report
        before = r.goals, r.proved, len(r.failures)
        changes: set[tuple[int, int | None]] = set()
        lent: set[str] = set()
        found = [len(frame.found) for frame in self.frames]
        while True:
            again: set[object] = set()
            out = self.attempt(s, st.fork(), changes, lent, again)
            if not again:
                return out
            # Start over, with less taken for granted at the start of each round.
            r.goals, r.proved = before[:2]
            del r.failures[before[2] :]
            for frame, n in zip(self.frames, found):
                del frame.found[n:]
            changes |= {x for x in again if isinstance(x, tuple)}
            lent |= {x for x in again if isinstance(x, str)}

    def attempt(self, s: ast.While | ast.For, st: State, changes: set[tuple[int, int | None]], lent: set[str], again: set[object]) -> list[tuple[str, State]]:
        body, invariants, measure = list(s.body), [], None
        while body and (kind := contract_call(body[0])) in ("invariant", "decreases"):
            first = body.pop(0)
            assert isinstance(first, ast.Expr) and kind
            self.m.contract_name(first, kind, self.f)
            if kind == "invariant":
                invariants.append(argument(first))
            elif measure is not None or isinstance(s, ast.For):
                raise Unsupported(first, "a `for` loop always ends, so it needs no decreases(...)" if isinstance(s, ast.For) else "one decreases(...) is enough")
            else:
                measure = argument(first)
        names = {n for x in body for n in bound_names(x)}
        span: Span | None = None
        own: set[str] = set()
        # Those of them that the body gives another value as well.
        given: set[str] = set()
        if isinstance(s, ast.For):
            span = self.span(s.target, s.iter, st)
            own = span.variables()
            # The loop sets these each time round, so giving them other values in between makes no difference to it.
            given = names & own
            names -= own
            if span.source is not None:
                self.pinned.add(span.source[0])
        elif measure is None:
            self.loops_end = False
        known = names & st.env.keys()

        def establish(x: State, at: z3.ArithRef | None, when: str) -> None:
            x.env = {n: v for n, v in x.env.items() if n not in own}
            if span and span.counter and at is not None:
                x.env[span.counter] = V(INT, at)
            self.invariant = True
            try:
                for inv in invariants:
                    self.prove("invariant", f"{ast.unparse(inv)} ({when})", inv, self.contract(inv, x), x)
                    if any(isinstance(n, ast.Name) and n.id == "old" for n in ast.walk(inv)):
                        self.as_python(inv, x)
            finally:
                self.invariant = False

        self.apart(s, st, known, st)
        establish(st.fork(), span.low if span else None, "before the loop")

        # From here on, only the invariants are known about what the loop changes.
        head = st.fork()
        head.abstract = True
        head.env = {n: v for n, v in head.env.items() if n not in own and (n not in names or n in known)}
        head.errors -= names | own
        for i in {i for i, _ in changes}:
            t, fields = self.kinds[i], {f for j, f in changes if j == i and f is not None}
            head.heap[i] = self.partly("object", t, head.heap[i], fields, head) if fields else self.fresh("list", t, head)
        for n in sorted(known):
            v = st.env[n]
            e = self.fresh(n, v.t, head)
            if isinstance(v, Ref):
                head.env[n] = self.keep(v.t, e, head, v.id in self.foreign or n in lent)
            else:
                head.env[n] = V(v.t, e, changeable(v.t))
        renamed = {v.id for n in known if isinstance(v := head.env[n], Ref)}
        base = dict(head.heap)
        at = None
        if span:
            at = z3.Int(self.names(span.counter or "i"))
            head.facts += [span.low <= at, z3.Or(at <= span.high, at == span.low)]
            if span.counter:
                head.env[span.counter] = V(INT, at)
        with self.silently():
            for inv in invariants:
                head.facts.append(self.contract(inv, head))
        untested = dict(head.heap)
        test = at < span.high if span else self.truth(s.test, head) if isinstance(s, ast.While) else z3.BoolVal(True)
        if measure is not None and any(not head.heap[i].eq(e) for i, e in untested.items()):
            raise Unsupported(s, "the condition of this loop changes something, so decreases(...) is not clear; do that inside the loop")
        changing = any(not head.heap[i].eq(e) for i, e in untested.items())
        inside, after = head.fork(test), head.fork(z3.Not(test))
        if span and at is not None:
            inside.env |= self.round(span, at)
            if span.item and isinstance(v := inside.env[span.item], V):
                inside.env[span.item] = V(v.t, v.e, v.inner)
        if changing:
            # Python works the invariants out after the condition. They need not hold then, but they must not fail.
            for inv in invariants:
                self.as_python(inv, inside)
        start = self.measure(measure, inside) if measure is not None else None
        if span and span.counter and at is not None and span.counter in st.env and st.env[span.counter].t == INT:
            # The last number or, if there was none, what it was before.
            after.env[span.counter] = V(INT, z3.If(at > span.low, at - 1, self.look(st.env[span.counter], st)))
        ends = [after]
        going = len(self.going)
        if span and (span.source is not None or span.loose):
            self.going.append(span.source or (-1, None))
        try:
            rounds = self.block(body, inside)
        finally:
            del self.going[going:]
        for kind, x in rounds:
            if span and span.source is not None and (moved := self.moved(span.source[0], base, x)) and span.source[1] in (None, *moved):
                raise Unsupported(s, "this changes the list, dict or set that the loop goes through")
            if kind == "break":
                ends.append(x)
                continue
            for i, e in base.items():
                if i not in renamed and i in x.heap:
                    again |= {(i, f) for f in self.moved(i, base, x)} - changes
            for n in known:
                if n not in x.env:
                    raise Unsupported(s, f"`{n}` may be of another type after a round of this loop")
                was, now = head.env[n], x.env[n]
                if was.t != now.t:
                    raise Unsupported(s, f"`{n}` changes from {was.t} to {now.t} in this loop; give it a type first, as in `{n}: {now.t}`")
                if isinstance(was, Ref) and isinstance(now, Ref) and now.id in self.foreign and was.id not in self.foreign:
                    again.add(n)
            self.apart(s, x, known, st)
            establish(x, at + 1 if at is not None else None, "after each round")
            if measure is not None:
                assert start is not None
                now_measure = self.measure(measure, x)
                self.prove("decreases", ast.unparse(measure), measure, z3.And(start >= 0, now_measure < start), x)
        out = []
        for x in ends:
            # A variable the loop may never have reached has no certain value.
            counted = span.counter if span and span.counter in st.env and st.env[span.counter].t == INT and span.counter not in given else None
            x.env = {n: v for n, v in x.env.items() if n in st.env and (n not in own or n == counted)}
            x.errors &= head.errors
            out.append(("next", x))
        return out

    def moved(self, i: int, before: Heap, now: State) -> list[int | None]:
        """What changed of it: the fields of an object, or [None] for anything else."""
        if now.heap[i].eq(before[i]):
            return []
        return [*self.apart_in(self.kinds[i], before[i], now.heap[i])] if self.kinds[i].kind == "object" else [None]

    def apart(self, s: ast.AST, st: State, known: set[str], before: State) -> None:
        """The start of a round takes each list the loop gives a new value for one that nothing else has."""
        for n in known:
            v = st.env[n]
            if not isinstance(v, Ref):
                continue
            others = {w.id for m, w in st.env.items() if m != n and m in before.env and isinstance(w, Ref)} | {w.id for w in self.entry.values() if isinstance(w, Ref)} | self.pinned
            if v.id in others and not self.tracking:
                # Nothing is changed here, but callers must not think that these are two lists.
                self.new = False
            elif v.id in others:
                raise Unsupported(s, f"`{n}` is a second name for a list, dict or set when this loop starts a round; make a copy, such as list(...)")

    # ---- calls ----

    def apply(self, name: str, g: Function, e: ast.Call, st: State, this: ast.expr | None = None) -> Value:
        lending, original = self.lending is e, g
        dropped = self.dropped is e
        waited, self.waiting = e in self.waiting, ()
        if g.waits != waited:
            raise Unsupported(e, f"{name} is async, so it needs `await` right before the call" if g.waits else f"{name} is not async, so there is nothing to wait for")
        if waited:
            self.found_waiting.add(e)
            if self.together and g.raises:
                raise Unsupported(e, f"{name} can raise an error, which leaves the others in asyncio.gather running; wait for it by itself")
        views = self.views
        a = g.node.args
        order = [p.arg for p in [*a.posonlyargs, *a.args, *a.kwonlyargs]]
        own = 1 if this else 0
        given = {order[0]: this} if this else {}
        given |= self.arguments(order[own:], len(a.posonlyargs) + len(a.args) - own, {p.arg for p in [*a.posonlyargs, *a.args[:own]]}, e, name)
        defaults = dict(zip(reversed([p.arg for p in [*a.posonlyargs, *a.args]]), reversed(a.defaults)))
        defaults |= {p.arg: d for p, d in zip(a.kwonlyargs, a.kw_defaults) if d}
        for n in g.params:
            if n not in given and n not in defaults:
                raise Unsupported(e, f"{name} also needs {n}")
        values: dict[str, Value] = {}
        known: Known = {}
        for n, x in given.items():
            if (t := g.params[n]).kind == "call":
                continue
            want = swap(t, known)
            # A new object goes on to be filled in by the `__init__` above this one.
            v = st.env[x.id] if x is this and g.sets and isinstance(x, ast.Name) else self.ev(x, st, None if has_var(t) and set(self.variables(t)) - set(known) else want)
            learn(t, v.t, known)
            values[n] = self.named(v, x, st) if n in g.modifies else v
        # A function looks at the variables it uses only when it is called.
        for n, x in given.items():
            if (t := g.params[n]).kind == "call":
                values[n] = self.function(x, t, known, name, g, st)
        if g.names:
            g = self.instance(name, g, known, e)
        args: dict[str, Value] = {}
        # Which list an argument is, where only its value is passed on.
        came_from: dict[str, int] = {}
        for n, t in g.params.items():
            given_as = values.get(n)
            v = values[n] if n in values else self.ev(defaults[n], st, t)
            at = given.get(n, e)
            if v.t != t:
                w = self.fit(V(v.t, self.look(v, st)), t, at, st)
                # It is still the same list, which matters if the function changes another argument.
                v = V(w.t, self.look(w, st), changeable(t) and (isinstance(v, Ref) or v.inner))
                if isinstance(given_as, Ref):
                    came_from[n] = given_as.id
            args[n] = v
        for n in g.modifies:
            v = args[n]
            if not isinstance(v, Ref):
                raise Unsupported(e, f"{name} changes {n}, so it needs a list, dict or set with a name")
            if any(map(changeable, v.t.args)) and v.id not in self.making:
                # It may change the lists inside this one as well.
                self.views = views
                for f in ({i for m, i in touched(original) if m == n} if v.t.kind == "object" else {None}):
                    self.held(v, e, f)
            if any(m != n and isinstance(w, Ref) and self.together_with(v.id, w.id) for m, w in args.items()):
                raise Unsupported(e, f"{name} changes {n}, so the same one cannot also be given as another argument")
            if any(m != n and isinstance(w, V) and w.inner and self.together_with(v.id, came_from.get(m, v.id)) for m, w in args.items()):
                raise Unsupported(e, f"{name} changes {n}, and another argument may hold it too; pass a copy")
        if not original.home.library:
            self.calls.add(original)
        env, old = st.env, st.old
        st.env, st.old = args, None
        try:
            with self.reading(g, e):
                for x in g.requires:
                    with self.silently():
                        claim = self.contract(x, st)
                    self.prove("requires", f"{ast.unparse(x)}, needed by {name}", e, claim, st)
                # First of all, since a call that ends in an error has to get there too.
                if original is self.f and g.decreases:
                    with self.silently():
                        now = self.measure(g.decreases, st)
                    assert self.start is not None
                    self.prove("decreases", f"{ast.unparse(g.decreases)}, for the call to {name}", e, z3.And(self.start >= 0, now < self.start), st)
                for error, x in g.raises:
                    with self.silently():
                        when = self.contract(x, st)
                    mine = [w for n, w in self.throws if n == error]
                    end = st.fork(when)
                    end.env, end.old = dict(env), old
                    if self.handles(error):
                        # What it leaves in the things it changes is not known then.
                        end.abstract |= bool(g.modifies)
                        for n in g.modifies:
                            v = args[n]
                            assert isinstance(v, Ref)
                            self.write(v, self.anything(n, v, original, end), e, end)
                        self.caught(error, end, e)
                        st.facts.append(z3.Not(when))
                    elif mine:
                        # The error passes through, which must be when this function says that it raises it.
                        end.abstract |= bool(g.modifies)
                        # It may have changed them before it raised the error.
                        for n in g.modifies:
                            v = args[n]
                            assert isinstance(v, Ref)
                            self.write(v, self.anything(n, v, original, end), e, end)
                        self.escape(error, end, e)
                        allowed = z3.And(z3.Or(*mine), *[z3.Not(w) for n, w in self.throws if n != error])
                        self.prove("raises", f"{name} only raises {error} when this function should: {ast.unparse(x)}", e, z3.Implies(when, allowed), st)
                        st.facts.append(z3.Not(when))
                    else:
                        self.prove("raises", f"{name} does not raise {error}: {ast.unparse(x)}", e, z3.Not(when), st)
                before = dict(st.heap)
                for n in g.modifies:
                    v = args[n]
                    assert isinstance(v, Ref)
                    self.write(v, self.anything(n, v, original, st), e, st)
                if g.sets and self.unfinished(made := args[next(iter(g.params))], st):
                    st.missing -= set(g.sets)
                itself = args[first] if this and original.itself and (first := next(iter(g.params))) in args else None
                if isinstance(itself, Ref) and itself.id in self.part_of:
                    itself = None
                r = itself or (V(g.ret, self.fresh(name, g.ret, st)) if g.ret != NONE else NOTHING)
                st.abstract = True
                st.old = before
                with self.silently():
                    for p in g.ensures:
                        st.facts.append(self.promise(p, r, args, st))
        finally:
            st.env, st.old = env, old
        if itself:
            return itself
        if changeable(g.ret) and not makes_new(original):
            if self.tracking and not lending and not dropped:
                raise Unsupported(e, f"what {name} returns may be one of its arguments, or something in them, which could change; return a copy from it")
            if lending:
                # It may be any list there is, so none may change before the function returns.
                self.packed += st.heap.items()
            return V(r.t, r.e, True)
        return r


    def together_with(self, a: int, b: int) -> bool:
        """Whether one of these is the other, or a part of it."""
        def around(i: int | None) -> Iterator[int]:
            while i is not None:
                yield i
                i = self.part_of.get(i)

        return a in around(b) or b in around(a)

    def anything(self, n: str, v: Ref, g: Function, st: State) -> z3.ExprRef:
        """What a call may leave in something that it changes."""
        if v.t.kind == "object":
            return self.partly(n, v.t, self.look(v, st), {i for m, i in touched(g) if m == n}, st)
        return self.fresh(n, v.t, st)

    def variables(self, t: Type) -> list[Type]:
        return [t] if t.kind == "var" else [v for a in (*t.args, *t.given) for v in self.variables(a)]

    def instance(self, name: str, g: Function, known: Known, e: ast.Call) -> Function:
        """A generic function for the types it is used with here. It is proved once, for values that nothing is known about."""
        for n, v in g.names.items():
            t = known.get(v)
            if t is None:
                raise Unsupported(e, f"what `{n}` is for this call of {name} is not clear from its arguments")
            if changeable(t) or t == NONE or t.kind in ("optional", "call"):
                raise Unsupported(e, f"`{n}` of {name} would be {t} here, but only types of values that cannot change and are not None are supported")
            if (has_float(t) or has_var(t)) and compares(g):
                if has_float(t):
                    raise Unsupported(e, f"{name} compares values of type `{n}`, which would be {t} here, and nan is not equal to itself")
                self.compares = True
        for t in [*g.params.values(), g.ret]:
            self.keys(swap(t, known), name, e)
        return replace(g, params={n: swap(t, known) for n, t in g.params.items()}, ret=swap(g.ret, known))

    def keys(self, t: Type, name: str, e: ast.Call) -> None:
        if t.kind in ("dict", "set") and t.args[0] not in KEYS and t.args[0].kind != "var":
            raise Unsupported(e, f"{name} would have a {t} here, which is not supported")
        for a in t.args:
            self.keys(a, name, e)

    def function(self, x: ast.expr, want: Type, known: Known, name: str, g: Function, st: State, stays: bool = False) -> Value:
        """A function as an argument or, if it `stays`, as a result. It must work for every value, since it is not known which
        ones it will get."""
        *takes, gives = want.args
        if isinstance(x, ast.Call):
            v = self.ev(x, st)
            for a, b in zip(want.args, v.t.args if v.t.kind == "call" and len(v.t.args) == len(want.args) else ()):
                learn(a, b, known)
            if v.t != Type("call", tuple(swap(t, known) for t in want.args)):
                raise Unsupported(x, f"expected {want}, found {v.t}: {ast.unparse(x)}")
            return v
        own_type: Type | None = None
        if isinstance(x, ast.Name) and x.id in st.inner:
            s = next(s for s in self.f.node.body if isinstance(s, ast.FunctionDef) and s.name == x.id)
            x, own_type = self.as_lambda(s), self.says(s)
            if len(own_type.args) == len(want.args):
                for a, b in zip(want.args, own_type.args):
                    learn(a, b, known)
            if own_type != Type("call", tuple(swap(t, known) for t in want.args)):
                raise Unsupported(s, f"expected {want}, found {own_type}: {s.name}")
        if isinstance(x, ast.Name) and x.id in st.env and (v := st.env[x.id]).t.kind == "call":
            if len(v.t.args) == len(want.args):
                for a, b in zip(want.args, v.t.args):
                    learn(a, b, known)
            if v.t != Type("call", tuple(swap(t, known) for t in want.args)):
                raise Unsupported(x, f"expected {want}, found {v.t}: {ast.unparse(x)}")
            return v
        own = dotted(x) if isinstance(x, (ast.Name, ast.Attribute)) else None
        if own and own.split(".")[0] not in self.local | st.env.keys():
            if own in self.m.functions:
                return self.by_name(self.m.functions[own], x, want, known, st)
            if own in ("len", "abs", "str", "min", "max"):
                self.builtin(x, own, st)
                names = [f"x{i + 1}" for i in range(len(takes))]
                call = ast.Call(ast.Name(own, ast.Load()), [ast.Name(n, ast.Load()) for n in names], [])
                x = ast.copy_location(ast.Lambda(ast.arguments([], [ast.arg(n) for n in names], None, [], [], None, []), call), x)
                for n in ast.walk(x):
                    ast.copy_location(n, x)
        if not isinstance(x, ast.Lambda):
            raise Unsupported(x, f"{name} needs a function here: a lambda, or the name of a function with a contract: {ast.unparse(x)}")
        a = x.args
        if a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs or a.defaults or len(a.args) != len(takes):
            raise Unsupported(x, f"this lambda must take {len(takes)} value{'s' if len(takes) > 1 else ''}: {ast.unparse(x)}")
        ts = [swap(t, known) for t in takes]
        if any(set(self.variables(t)) - set(known) for t in takes):
            raise Unsupported(x, f"what this lambda takes is not clear from the other arguments: {ast.unparse(x)}")
        inside = {p.arg for p in a.args}
        # What is returned can hold on to this one.
        later = stays or g.ret.kind == "call"
        if later and not stays:
            for n in ast.walk(x.body):
                if isinstance(n, ast.Name) and n.id not in inside and n.id in st.env and not self.settled(n.id):
                    raise Unsupported(x, f"what {name} returns can use this function later, and `{n.id}` may have another value by then; give that value a name of its own")
        if g.modifies or g.waits or later:
            for n in ast.walk(x.body):
                if isinstance(n, ast.Name) and n.id not in inside and n.id in st.env and changeable(st.env[n.id].t):
                    raise Unsupported(x, f"this function can be used after {name} has ended, and looks at `{n.id}`, which can change" if later else f"{name} {'waits for others' if g.waits else 'changes something'}, and this lambda uses `{n.id}`, which can change")
        end, xs = st.fork(), [z3.Const(self.names(p.arg), sort(t)) for p, t in zip(a.args, ts)]
        end.env |= {p.arg: V(t, v) for p, t, v in zip(a.args, ts, xs)}
        end.old = None
        # Like in all(...), nothing can be called or changed, and it must not fail, even inside `try`.
        self.pure += 1
        try:
            to = swap(gives, known)
            v = self.ev(x.body, end, None if set(self.variables(gives)) - set(known) else to)
            learn(gives, v.t, known)
            to = swap(gives, known)
            answer = self.plain(x.body, to, end) if v.t != to else self.look(v, end)
        finally:
            self.pure -= 1
        if changeable(to) or to == NONE:
            raise Unsupported(x, f"this lambda gives back a {to}, which is not supported: {ast.unparse(x)}")
        return V(Type("call", (*ts, to)), z3.Lambda(xs, answer))

    def settled(self, name: str) -> bool:
        """Whether a variable keeps the value that it has now, wherever this function goes from here."""
        given = sum(n == name for s in self.f.body for n in bound_names(s))
        loops = [x for x in ast.walk(self.f.node) if isinstance(x, (ast.For, ast.While))]
        return given + (name in self.f.params) == 1 and not any(n == name for x in loops for n in bound_names(x))

    def by_name(self, k: Function, x: ast.expr, want: Type, known: Known, st: State) -> Value:
        *takes, gives = want.args
        what, a = ast.unparse(x), k.node.args
        if k.waits:
            raise Unsupported(x, f"`{what}` is async, so it cannot be given as {want}")
        if k.names or a.kwonlyargs or len(k.params) != len(takes) or any(t.kind == "call" or changeable(t) for t in [*k.params.values(), k.ret]) or k.ret == NONE:
            raise Unsupported(x, f"`{what}` cannot be given as {want}: it must take {len(takes)} value{'s' if len(takes) > 1 else ''}, and neither they nor its result can be None or something that can change")
        for t, own in zip(want.args, [*k.params.values(), k.ret]):
            learn(t, own, known)
        t = Type("call", (*k.params.values(), k.ret))
        if t != Type("call", tuple(swap(w, known) for w in want.args)):
            raise Unsupported(x, f"expected {Type('call', tuple(swap(w, known) for w in want.args))}, found {t}: {what}")
        if not k.home.library:
            self.passed.add(k)
        f = z3.Const(self.names(k.name), sort(t))
        xs = [z3.Const(self.names(n), sort(p)) for n, p in k.params.items()]
        given: dict[str, Value] = {n: V(p, v) for (n, p), v in zip(k.params.items(), xs)}
        end = st.fork()
        end.env, end.old = given, None
        start = len(end.facts)
        self.pure += 1
        try:
            with self.reading(k, x):
                for r in k.requires:
                    with self.silently():
                        claim = self.contract(r, end)
                    self.prove("requires", f"{ast.unparse(r)}, needed by {what} for every value it could get", x, claim, end)
                for error, r in k.raises:
                    with self.silently():
                        when = self.contract(r, end)
                    self.prove("raises", f"{what} does not raise {error} for any value it could get: {ast.unparse(r)}", x, z3.Not(when), end)
                end.old = dict(end.heap)
                answer = z3.Select(f, *xs)
                with self.silently():
                    for p in k.ensures:
                        end.facts.append(self.promise(p, V(k.ret, answer), given, end))
        finally:
            self.pure -= 1
        if new := end.facts[start:]:
            st.facts.append(z3.ForAll(xs, z3.And(*new), patterns=[answer]))
        st.abstract = True
        return V(t, f)


def takes_none(p: ast.pattern) -> bool:
    """Whether None fits this pattern."""
    match p:
        case ast.MatchSingleton(value=None) | ast.MatchAs(pattern=None):
            return True
        case ast.MatchAs(pattern=ast.pattern() as x):
            return takes_none(x)
        case ast.MatchOr(patterns=ps):
            return any(map(takes_none, ps))
    return False


def uses(f: Function) -> set[Function]:
    """The functions that this one names, and every method with a name that it uses, since the class is not known yet."""
    called = {n.attr for n in ast.walk(f.node) if isinstance(n, ast.Attribute)}
    if any(isinstance(n, ast.With) for n in ast.walk(f.node)):
        called |= {"__enter__", "__exit__"}
    if any(isinstance(n, (ast.Name, ast.Attribute)) and (t := f.home.records.get(dotted(n) or "")) and not t.alike for n in ast.walk(f.node)):
        called.add("__init__")
    methods = {g for own in f.home.project.methods.values() for n, g in own.items() if n.split(".")[-1] in called and isinstance(g, Function)}
    return methods | {g for n in ast.walk(f.node) if isinstance(n, (ast.Name, ast.Attribute)) and (g := f.home.functions.get(dotted(n) or ""))}


def reach(g: Function) -> set[Function]:
    """The functions that this one can depend on, in any file."""
    found, todo = {g}, [g]
    while todo:
        f = todo.pop()
        more = uses(f) - found
        found |= more
        todo += more
    return found


def touched(g: Function) -> set[tuple[str, int]]:
    """Which fields of its parameters a function changes. It leaves all others as they are, whether its contract says so or not."""
    known = g.home.project.touched
    if g not in known:
        some = [f for f in reach(g) if f not in known and any(f.params[n].kind == "object" for n in f.modifies)]
        known |= {f: set() for f in [g, *some]}
        changed = True
        while changed:
            changed = False
            for f in some:
                r = Run(f, Report(f.name, 0), 1000, dry=True).go()
                new = {(n, i) for n in f.modifies for i in range(len(f.params[n].fields))} if r.report.status == "unsupported" else r.touched
                if not new <= known[f]:
                    known[f] = known[f] | new
                    changed = True
    return known[g]


def compares(g: Function) -> bool:
    """Whether a generic function looks at which of the values it knows nothing about are equal."""
    known = g.home.project.compares
    if g not in known:
        some = [f for f in reach(g) if f.names and f not in known]
        known |= dict.fromkeys(some, False)
        changed = True
        while changed:
            changed = False
            for f in some:
                if not known[f] and ((r := Run(f, Report(f.name, 0), 1000, dry=True).go()).compares or r.report.status == "unsupported"):
                    known[f] = changed = True
    return known[g]


def makes_new(g: Function) -> bool:
    """Whether what a function returns is always made by it, so that nobody else has it."""
    if not changeable(g.ret):
        return True
    known = g.home.project.makes_new
    if g not in known:
        found = reach(g)
        # Take it for granted at first, so that recursion works, and give up on those that turn out not to.
        unsure = [f for f in found if changeable(f.ret) and f not in f.home.project.makes_new]
        for f in unsure:
            f.home.project.makes_new[f] = True
        changed = True
        while changed:
            changed = False
            for f in unsure:
                new = f.home.project.makes_new
                if new[f] and not Run(f, Report(f.name, 0), 1000, dry=True).go().new:
                    new[f] = False
                    changed = True
    return known[g]


def check(source: str | bytes, timeout: int = 10_000, only: set[str] | None = None, path: Path | None = None, files: Files | None = None) -> list[Report]:
    """Check every function in the source that has a contract, or `only` some of them. Imports from other files need the path."""
    try:
        return prove(load(source, path, files), timeout, only)
    except RecursionError:
        raise ValueError("this file is too deeply nested") from None


def prove(m: Module, timeout: int, only: set[str] | None = None) -> list[Report]:
    runs = m.project.runs
    own = [f for n, f in m.functions.items() if f.home is m and (only is None or n in only)]
    # Functions in other files that these rely on are proved too, once for all files.
    needed: set[Function] = set()
    todo = list(own)
    while todo:
        f = todo.pop(0)
        if f in needed:
            continue
        needed.add(f)
        if f not in runs:
            runs[f] = Run(f, report(f), timeout).go()
        if only is None:
            todo += sorted(runs[f].calls | runs[f].passed, key=lambda g: (str(g.home.path), g.node.lineno))
    if only is not None:
        return [r for n, r in m.reports.items() if n in only]
    # A proof that used another function's promise counts only if that promise is proved.
    proved = {f for f in needed if report(f).status == "verified"}
    trusted = set(proved)
    # One that is given to another function must always end, since its promise is relied on for values it is never called with.
    while weak := {f for f in trusted if not runs[f].calls <= trusted or not runs[f].passed <= endings(trusted, runs)}:
        trusted -= weak
    ending = endings(trusted, runs)
    for f in ending:
        report(f).terminates = True
    for f in proved - trusted:
        def listed(some: set[Function], home: Module = f.home) -> str:
            return ", ".join(sorted(c.name + ("" if c.home is home or not c.home.path else f" in {c.home.path.name}") for c in some))

        report(f).status = "conditional"
        if endless := (runs[f].passed & proved) - ending:
            report(f).message = f"it gives {listed(endless)} to another function, which is not proved to always end"
        else:
            report(f).message = f"it relies on {listed((runs[f].calls | runs[f].passed) - trusted)}, which is not proved"
    return sorted([*m.reports.values(), *m.misplaced], key=lambda r: r.line)


def endings(trusted: set[Function], runs: Mapping[Function, Run | Done]) -> set[Function]:
    """Those that end by themselves, and then those that only use such functions."""
    ending: set[Function] = set()
    while more := {f for f in trusted - ending if runs[f].loops_end and runs[f].passed <= ending and all(c in ending or (c is f and f.decreases is not None) for c in runs[f].calls)}:
        ending |= more
    return ending


def report(f: Function) -> Report:
    return f.home.reports[f.name]
