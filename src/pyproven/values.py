"""Values while a function is run symbolically, and what is known at one point of it."""

from __future__ import annotations

import ast
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field

import z3

from .module import Failure, Function, Module, Report, Unsupported
from .types import CHANGING, FLOAT, INT, NONE, Names, Type, by_identity, changeable, choose, equal, facts, fresh, has_var, is_nothing, nothing, payload, show, some

Heap = dict[int, z3.ExprRef]


@dataclass(frozen=True)
class V:
    """A value. `inner` marks a list, dict or set that also belongs to something else, so changes to it could go unseen."""

    t: Type
    e: z3.ExprRef
    inner: bool = False
    # A whole number written in the code, which may stand next to a float.
    written: int | None = None


@dataclass(frozen=True)
class Ref:
    """A list, dict or set with an identity: every name for it sees its changes."""

    id: int
    t: Type


Value = V | Ref
# What Python raises where one of these goals fails.
RAISED = {"key": "KeyError", "index": "IndexError", "division": "ZeroDivisionError"}
NOTHING = V(NONE, z3.BoolVal(True))


@dataclass
class State:
    env: dict[str, Value]
    facts: list[z3.BoolRef]
    heap: Heap = field(default_factory=dict)
    # The heap that old(...) looks at.
    old: Heap | None = None
    # Set once a loop or call has replaced real values by whatever its contract allows.
    abstract: bool = False
    # The names that stand for an error being handled, as in `except KeyError as e`.
    errors: frozenset[str] = frozenset()
    # The functions inside this one that have been defined by now.
    inner: frozenset[str] = frozenset()
    # In `__init__`, the fields of the new object that have no value yet.
    missing: frozenset[str] = frozenset()

    def fork(self, *facts: z3.BoolRef) -> State:
        return State(dict(self.env), [*self.facts, *facts], dict(self.heap), self.old, self.abstract, self.errors, self.inner, self.missing)


@dataclass
class Frame:
    """A `try` whose body is being run. One with `finally` has another one around it for that."""

    # The errors that each handler takes.
    handlers: list[list[str]]
    # How many errors were being handled when it began.
    depth: int
    # The handler, the error, and how things were when it was raised. For `finally`, what happens after it instead of the handler.
    found: list[tuple[int | Callable[[State], None], str, State]] = field(default_factory=list)
    final: bool = False


class NeedsTracking(Exception):
    """The function changes something, so it has to be run again with care for which names mean the same list."""


def quantified(e: z3.ExprRef) -> bool:
    seen, todo = set(), [e]
    while todo:
        x = todo.pop()
        if x.get_id() in seen:
            continue
        seen.add(x.get_id())
        if z3.is_quantifier(x) and not x.is_lambda():
            return True
        todo += [x.body()] if z3.is_quantifier(x) else x.children()
    return False


class Values:
    """What running a function needs apart from its statements and expressions."""

    m: Module
    f: Function
    local: set[str]
    frames: list[Frame]

    def __init__(self, f: Function, report: Report, timeout: int, dry: bool = False) -> None:
        self.f, self.report, self.timeout = f, report, timeout
        # Only find out whether results are new. Nothing is proved.
        self.dry = dry
        self.m, self.local = f.home, f.local
        self.names = Names()
        self.tracking = bool(f.modifies)
        self.ids = 0
        self.kinds: dict[int, Type] = {}
        # Lists that someone else may also have.
        self.foreign: set[int] = set()
        self.entry: dict[str, Value] = {}
        self.entry_heap: Heap = {}
        # Inside a contract, or inside all(...) and any(...), nothing can be called or changed.
        self.pure = 0
        # Set while reading a contract that was already checked to make sense.
        self.quiet = 0
        self.probing = False
        self.returning = False
        # The expression whose value is given back as it is, or put into the result as it is.
        self.lending: ast.expr | None = None
        # The lists, dicts and sets in what is returned.
        self.returned: list[int] = []
        # The same, with what was in them when they were put into the result.
        self.packed: list[tuple[int, z3.ExprRef]] = []
        # How many lists inside others the current statement has looked at and may still be holding.
        self.views = 0
        # While a part of something is being changed under a name of its own: what it is a part of.
        self.part_of: dict[int, int] = {}
        # And in which of its fields.
        self.part_in: dict[int, int | None] = {}
        # Those in which another list or object was put, even if it is equal to the one before.
        self.swapped: set[int] = set()
        # What the loops around this go through, with the field if it is a part of an object. -1 if it is not known what it is.
        self.going: list[tuple[int, int | None]] = []
        # The fields of parameters that this changes, by the name of the parameter and their place.
        self.touched: set[tuple[str, int]] = set()
        # Whether every result is a list, dict or set that nothing else has.
        self.new = True
        # Whether this looks at which values of an unknown type are equal.
        self.compares = False
        # The calls of async functions that were waited for.
        self.found_waiting: set[ast.expr] = set()
        self.result: tuple[Type, z3.ExprRef] | None = None
        # The object that is being made, if this is an `__init__`.
        self.starting = next(iter(f.params)) if f.sets else None
        # Objects that were just made, and that nothing else knows yet.
        self.making: set[int] = set()
        # A call whose result nobody looks at.
        self.dropped: ast.expr | None = None
        # For a `with` on something in a field: how that is when the body starts, by the call that ends it.
        self.stays: dict[ast.Call, z3.ExprRef] = {}

    def fresh(self, name: str, t: Type, st: State) -> z3.ExprRef:
        e = fresh(name, t, self.names)
        st.facts += facts(t, e, self.names)
        return e

    def keep(self, t: Type, e: z3.ExprRef, st: State, foreign: bool = False) -> Ref:
        self.ids += 1
        self.kinds[self.ids] = t
        st.heap[self.ids] = e
        if foreign:
            self.foreign.add(self.ids)
        return Ref(self.ids, t)

    def look(self, v: Value, st: State) -> z3.ExprRef:
        """The value as it is now."""
        if isinstance(v, V):
            return v.e
        if v.id not in st.heap:
            raise Unsupported(self.f.node, "old(...) can only be used on what was there when the function was called")
        return st.heap[v.id]

    def named(self, v: Value, at: ast.AST, st: State) -> Value:
        """A value about to get a name, through which it could be changed."""
        if isinstance(v, Ref) or not changeable(v.t):
            return V(v.t, v.e) if isinstance(v, V) else v
        if v.inner and self.tracking:
            raise Unsupported(at, f"this also belongs to something else, where changes would go unseen; make a copy{self.copy_of(v, at)}: {ast.unparse(at)}")
        return self.keep(v.t, v.e, st, v.inner) if v.t.kind in CHANGING else v

    def placed(self, v: Value, at: ast.AST, st: State) -> V:
        """A value about to be put inside another one."""
        shared = isinstance(v, Ref) or v.inner
        if v.t.kind == "call":
            raise Unsupported(at, f"a function cannot be put in something else: {ast.unparse(at)}")
        if changeable(v.t) and shared and self.returning:
            if isinstance(v, Ref):
                self.returned.append(v.id)
                self.packed.append((v.id, self.look(v, st)))
            else:
                self.new = False
                # It is not known which of them this is a part of.
                self.packed += st.heap.items()
        if changeable(v.t) and shared and self.tracking and not self.pure and not self.returning:
            raise Unsupported(at, f"this could still be changed from outside; put a copy in{self.copy_of(v, at)}: {ast.unparse(at)}")
        return V(v.t, self.look(v, st), changeable(v.t) and shared)

    def copy_of(self, v: Value, at: ast.AST) -> str:
        """How to copy this with everything in it, if that is short."""
        t, x = v.t, ast.unparse(at)
        if t.kind in ("list", "dict", "set") and not any(map(changeable, t.args)):
            return f", such as {t.kind}({x})"
        if t.kind == "list" and (inner := t.args[0]).kind in ("list", "dict", "set") and not any(map(changeable, inner.args)):
            return f" with new {inner.kind}s in it, such as [{inner.kind}(x) for x in {x}]"
        return ", also of what is in it"

    def lent(self, *vs: Value) -> bool:
        """Whether a copy of these holds lists that something else has too. A copy of a list with a name always does."""
        return any(changeable(v.t.args[-1]) and (isinstance(v, Ref) or v.inner) for v in vs if v.t.kind in ("list", "dict"))

    # ---- types ----

    def fit(self, v: Value, t: Type, at: ast.AST, st: State) -> Value:
        """The value as a `t`. A value that may be None must be proved not to be."""
        if v.t == t:
            return v
        if t.kind == "optional":
            if v.t == NONE:
                return V(t, nothing(t))
            if v.t == t.args[0]:
                w = self.placed(v, at, st)
                return V(t, some(t, w.e), w.inner)
        if v.t.kind == "optional" and v.t.args[0] == t:
            e = self.look(v, st)
            self.prove("none", f"{ast.unparse(at)} is not None", at, z3.Not(is_nothing(v.t, e)), st)
            return V(t, payload(v.t, e), changeable(t))
        hint = ". Write a float, such as 1.0" if t == FLOAT and v.t == INT else ""
        if v.t.fields and v.t.home == t.home == str(self.f.home.path or "") and t.name in [c.name for c in self.f.home.line(v.t.name)]:
            hint = f". A {v.t} can do other things than a {t}, so it cannot take its place here" + ("; `Self`, from typing, is the class of the object itself" if self.f.where else "")
        raise Unsupported(at, f"expected {t}, found {v.t}: {ast.unparse(at)}{hint}")

    def same(self, a: Value, b: Value, at: ast.AST, st: State) -> tuple[Value, Value]:
        """Two values as one type."""
        if a.t == b.t:
            return a, b
        if isinstance(a, V) and a.written is not None and b.t == FLOAT:
            return self.as_float(a, at), b
        if isinstance(b, V) and b.written is not None and a.t == FLOAT:
            return a, self.as_float(b, at)
        if NONE in (a.t, b.t) and "optional" not in (a.t.kind, b.t.kind):
            t = Type("optional", (b.t if a.t == NONE else a.t,))
            return self.fit(a, t, at, st), self.fit(b, t, at, st)
        if a.t.kind == "optional":
            return a, self.fit(b, a.t, at, st)
        return self.fit(a, b.t, at, st), b

    def as_float(self, v: V, at: ast.AST) -> V:
        assert v.written is not None
        if abs(v.written) > 2**53:
            raise Unsupported(at, "this whole number is too large to stand next to a float")
        return V(FLOAT, z3.FPVal(float(v.written), z3.Float64()))

    def either(self, c: z3.BoolRef, a: Value, b: Value, at: ast.AST, st: State) -> Value:
        if isinstance(a, Ref) and a == b:
            return a
        if {a.t, b.t} == {INT, FLOAT}:
            raise Unsupported(at, "this is a whole number in one case and a float in the other; write a float, such as 1.0")
        a, b = self.same(a, b, at, st)
        shared = changeable(a.t) and any(isinstance(v, Ref) or v.inner for v in (a, b))
        if shared and self.tracking and not self.pure:
            raise Unsupported(at, "choosing between two lists, dicts or sets that can change is not supported; use if statements or make copies")
        return V(a.t, choose(c, a.t, self.look(a, st), self.look(b, st)), shared)

    def equal(self, a: Value, b: Value, at: ast.AST, st: State) -> z3.BoolRef:
        a, b = self.same(a, b, at, st)
        if a.t.kind == "call":
            raise Unsupported(at, f"two functions cannot be compared: {ast.unparse(at)}")
        if x := by_identity(a.t):
            raise Unsupported(at, f"`==` on a {x} asks whether it is the same object, which is not known here; compare its fields, or make it a dataclass: {ast.unparse(at)}")
        self.compares |= has_var(a.t)
        return equal(a.t, self.look(a, st), self.look(b, st), self.names)

    # ---- goals ----

    def prove(self, kind: str, text: str, at: ast.AST, claim: z3.BoolRef, st: State) -> None:
        if self.quiet and not self.probing:
            # The contract is read again where it is relied on. That reading it cannot fail was proved where it is written.
            st.facts.append(claim)
        if self.quiet:
            return
        # What a contract, all(...) or [...] works out must not fail, even inside `try`.
        if self.frames and kind in RAISED and not self.pure and self.caught(RAISED[kind], st.fork(z3.Not(claim)), at):
            st.facts.append(claim)
            return
        if self.dry:
            return
        self.report.goals += 1
        s = z3.Solver()
        s.set("timeout", self.timeout)
        s.add(*st.facts, z3.Not(claim))
        answer = s.check()
        rough = False
        if answer == z3.unknown:
            # What is true of all keys or items is what makes this hard. Without it, a proof still counts, and an example is only possible.
            rough, s = True, z3.Solver()
            s.set("timeout", min(self.timeout, 2000))
            s.add(*[x for x in [*st.facts, z3.Not(claim)] if not quantified(x)])
            answer = s.check()
            if answer == z3.sat and quantified(claim):
                answer = z3.unknown
        if answer == z3.unsat:
            self.report.proved += 1
        else:
            failure = Failure(getattr(at, "lineno", 0), kind, text, "false" if answer == z3.sat else "undecided", abstract=st.abstract or rough)
            if answer == z3.sat:
                model = s.model()
                # Short lists and texts are easier to read, and are shown in full.
                s.set("timeout", min(self.timeout, 1000))
                s.add(*[n <= 4 for v in self.entry.values() if (n := self.length(v)) is not None])
                if s.check() == z3.sat:
                    model = s.model()
                failure.example = {p: show(model, v.t, self.entry_heap[v.id] if isinstance(v, Ref) else v.e) for p, v in self.entry.items() if p != self.starting}
                if kind == "ensures" and self.result is not None:
                    failure.result = show(model, *self.result)
                # A dict or set the solver could not spell out may not exist.
                failure.abstract |= any("?" == x for x in failure.example.values())
            self.report.failures.append(failure)
        st.facts.append(claim)

    def caught(self, error: str, st: State, at: ast.AST) -> bool:
        """Whether a handler of this function takes this error, which then goes on from this state."""
        raise NotImplementedError

    def length(self, v: Value) -> z3.ArithRef | None:
        from .types import STR, size

        if v.t == STR or v.t.kind in ("list", "dict", "set"):
            return size(v.t, self.entry_heap[v.id] if isinstance(v, Ref) else v.e)
        return None

    @contextmanager
    def under(self, condition: z3.BoolRef, st: State, at: ast.AST) -> Iterator[None]:
        """Work something out that is only reached if the condition holds."""
        n, before = len(st.facts), dict(st.heap)
        st.facts.append(condition)
        yield
        new = st.facts[n + 1 :]
        del st.facts[n:]
        st.facts += [z3.Implies(condition, x) for x in new]
        if any(not st.heap[i].eq(e) for i, e in before.items()):
            raise Unsupported(at, "a list, dict or set is changed in one part of an expression only; use an if statement")
