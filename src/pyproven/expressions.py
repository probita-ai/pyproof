"""What each expression gives, and what has to be proved for it not to fail."""

from __future__ import annotations

import ast
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass

import z3

from .module import BUILTINS, CONTRACTS, Function, Unsupported, dotted, is_super
from .types import BOOL, CHANGING, FLOAT, INT, NONE, STR, Known, Type, can_be_key, changeable, facts, has_float, is_nothing, learn, make, nothing, part, payload, size, some, sort, swap, text
from .values import NOTHING, NeedsTracking, Ref, State, V, Value, Values

ROUND = z3.RNE()
# A place in something: which one of a list or dict, or the number of a field.
Step = tuple[Type, z3.ExprRef | int]


def at_least(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    return z3.If(a < b, b, a)


@dataclass
class Span:
    """What a loop goes through: the numbers from `low` up to `high`, and what each round gets."""

    low: z3.ArithRef
    high: z3.ArithRef
    # The variable that counts, if there is one.
    counter: str | None
    # The variable for the item, and the item at each place.
    item: str | None = None
    get: Callable[[z3.ArithRef], V] | None = None
    # The list it goes through, which must stay as it is.
    source: tuple[int, int | None] | None = None
    # Whether it may be a part of something else, and it is not known what.
    loose: bool = False
    # With `for k, v in d.items()`, the second variable.
    also: str | None = None
    get_also: Callable[[z3.ArithRef], V] | None = None

    def variables(self) -> set[str]:
        return {n for n in (self.counter, self.item, self.also) if n}


class Expressions(Values):
    calls: set[Function]

    def builtin(self, at: ast.AST, name: str, st: State) -> None:
        self.m.builtin(at, name)
        if name in self.local or name in st.env:
            raise Unsupported(at, f"`{name}` is given another meaning in this function")

    def code(self, at: ast.AST, what: str) -> None:
        if self.pure:
            raise Unsupported(at, f"a contract, all(...) or any(...) cannot {what}")

    @contextmanager
    def reading(self, g: Function, at: ast.AST) -> Iterator[None]:
        """Read a contract of another function, where names mean what they mean there."""
        before = self.m, self.local
        self.m, self.local = g.home, g.local
        try:
            yield
        except Unsupported as e:
            if g.home is not self.f.home and g.home.path:
                raise Unsupported(at, f"{e} (in line {e.line} of {g.home.path.name})") from None
            raise
        finally:
            self.m, self.local = before

    def plain(self, x: ast.expr, t: Type, st: State) -> z3.ExprRef:
        """The value of an expression that must be a `t`."""
        v = self.ev(x, st, t)
        return self.look(self.fit(v, t, x, st), st)

    def truth(self, x: ast.expr, st: State) -> z3.BoolRef:
        """Whether Python takes the value as true, where that is all that matters."""
        if isinstance(x, ast.BoolOp):
            return self.both(x.op, x.values, st)
        v = self.ev(x, st, BOOL)
        if v.t.kind == "var" or (v.t.kind == "optional" and v.t.args[0].kind == "var"):
            raise Unsupported(x, f"whether a value of any type counts as true is not known: {ast.unparse(x)}")
        return self.holds(v.t, self.look(v, st))

    def holds(self, t: Type, e: z3.ExprRef) -> z3.BoolRef:
        match t.kind:
            case "bool":
                return e
            case "int":
                return e != 0
            case "float":
                return z3.Not(z3.fpIsZero(e))
            case "None":
                return z3.BoolVal(False)
            case "str" | "list" | "dict" | "set":
                return size(t, e) > 0
            case "optional":
                return z3.And(z3.Not(is_nothing(t, e)), self.holds(t.args[0], payload(t, e)))
        return z3.BoolVal(True)

    def ev(self, e: ast.expr, st: State, hint: Type | None = None) -> Value:
        """`hint` is the type that is wanted, which an empty list or a None needs."""
        before = self.views
        v = self.given(e, st, hint)
        # What was looked at on the way is let go again, unless the value itself has something in it that can still change:
        # it is taken as it is now, and Python would see the change. A name is looked up again when it is used.
        self.views = before + (isinstance(v, V) and v.inner and changeable(v.t))
        return v

    def unfinished(self, v: Value | None, st: State) -> bool:
        """Whether this is the object that `__init__` is still filling in."""
        return bool(st.missing) and isinstance(v, Ref) and self.starting is not None and v == self.entry[self.starting]

    def holder(self, e: ast.Attribute, st: State, reads: bool = True) -> Value:
        """What `e` is a field of."""
        if isinstance(e.value, ast.Name) and self.unfinished(v := st.env.get(e.value.id), st):
            assert v
            if reads and e.attr in st.missing:
                raise Unsupported(e, f"`{ast.unparse(e)}` may have no value yet")
            return v
        return self.ev(e.value, st)

    def given(self, e: ast.expr, st: State, hint: Type | None) -> Value:
        if self.returning and not isinstance(e, (ast.Tuple, ast.List, ast.Set, ast.Dict, ast.IfExp, ast.ListComp)):
            # What is worked out on the way to a result is not itself the result, so the usual care is needed.
            self.returning, self.lending = False, e
            try:
                return self.value(e, st, hint)
            finally:
                self.returning, self.lending = True, None
        return self.value(e, st, hint)

    def value(self, e: ast.expr, st: State, hint: Type | None) -> Value:
        match e:
            case ast.Constant(value=None):
                return NOTHING
            case ast.Constant(value=bool() as v):
                return V(BOOL, z3.BoolVal(v))
            case ast.Constant(value=int() as v):
                return V(INT, z3.IntVal(v), written=v)
            case ast.Constant(value=float() as v):
                return V(FLOAT, z3.FPVal(v, z3.Float64()))
            case ast.Constant(value=str() as v):
                if any(ord(c) > 0x2FFFF for c in v):
                    raise Unsupported(e, "the solver does not know all the characters in this text")
                return V(STR, text(v))
            case ast.JoinedStr():
                return V(STR, self.joined(e, st))
            case ast.Name(id=name):
                if name in st.env:
                    if st.env[name].t.kind == "call":
                        raise Unsupported(e, f"`{name}` is a function, which can only be called or given to another function")
                    if self.unfinished(st.env[name], st):
                        raise Unsupported(e, f"`{name}` can only be used once all its fields have a value: {', '.join(sorted(st.missing))}")
                    return st.env[name]
                if name in st.errors:
                    raise Unsupported(e, f"`{name}` is an error, which can only be used in the message of another one, as in f\"...{{{name}}}\" or str({name})")
                raise Unsupported(e, f"`{name}` may have no value here" if name in self.local else f"`{name}` is not a parameter or variable of this function")
            case ast.UnaryOp(op=ast.Not()):
                return V(BOOL, z3.Not(self.truth(e.operand, st)))
            case ast.UnaryOp(op=ast.USub() | ast.UAdd()):
                v = self.number(e.operand, st)
                if isinstance(e.op, ast.UAdd):
                    return v
                if v.t == FLOAT:
                    return V(FLOAT, z3.fpNeg(v.e))
                return V(INT, -v.e, written=None if v.written is None else -v.written)
            case ast.BinOp():
                return self.binary(e, st, hint)
            case ast.BoolOp():
                return V(BOOL, self.both(e.op, e.values, st, strict=True))
            case ast.Compare():
                return V(BOOL, self.compare(e, st))
            case ast.IfExp():
                test = self.truth(e.test, st)
                with self.under(test, st, e):
                    a = self.ev(e.body, st, hint)
                with self.under(z3.Not(test), st, e):
                    b = self.ev(e.orelse, st, hint)
                return self.either(test, a, b, e, st)
            case ast.Attribute():
                if name := self.elsewhere(e, st):
                    raise Unsupported(e, f"`{name}` cannot be used: {self.m.unknown.get(name, 'functions and classes can only be called')}")
                v = self.holder(e, st)
                if v.t.kind == "optional" and v.t.args[0].fields:
                    v = self.fit(v, v.t.args[0], e.value, st)
                if e.attr not in v.t.fields:
                    raise Unsupported(e, f"{v.t} has no field `{e.attr}` that is known here")
                i = v.t.fields.index(e.attr)
                return V(v.t.args[i], part(v.t, self.look(v, st), i), changeable(v.t.args[i]))
            case ast.Subscript():
                return self.taken(e, st)
            case ast.List() | ast.Set() | ast.Dict() | ast.Tuple():
                return self.display(e, st, hint)
            case ast.ListComp():
                return self.mapped(e, st)
            case ast.Await():
                return self.wait(e, st)
            case ast.Call(func=ast.Call()):
                # `adder(3)(4)`.
                f = self.ev(e.func, st)
                if f.t.kind != "call":
                    raise Unsupported(e, f"{f.t} is not a function: {ast.unparse(e.func)}")
                return self.ask(f, e, st)
            case ast.Call(func=ast.Subscript(value=ast.Name() | ast.Attribute() as x)) if (name := dotted(x)) in self.m.records and name.split(".")[0] not in self.local | st.env.keys():
                return self.construct(self.m.records[name], self.m.defaults[name], e, st)
            case ast.Call(func=ast.Name(id=name)):
                return self.call(name, e, st, hint)
            case ast.Call(func=ast.Attribute()):
                if name := self.elsewhere(e.func, st):
                    return self.call(name, e, st, hint)
                return self.method(e, e.func, st)
        raise Unsupported(e, f"{type(e).__name__} is not supported yet: {ast.unparse(e)}")

    def number(self, x: ast.expr, st: State) -> V:
        v = self.ev(x, st)
        if v.t.kind == "optional" and v.t.args[0] in (INT, FLOAT):
            v = self.fit(v, v.t.args[0], x, st)
        if v.t not in (INT, FLOAT) or not isinstance(v, V):
            raise Unsupported(x, f"expected a number, found {v.t}: {ast.unparse(x)}")
        return v

    def joined(self, e: ast.JoinedStr, st: State) -> z3.SeqRef:
        out = text("")
        for x in e.values:
            if isinstance(x, ast.Constant):
                more = self.plain(x, STR, st)
            elif isinstance(x, ast.FormattedValue) and x.conversion == -1 and x.format_spec is None:
                more = self.written_out(self.ev(x.value, st), x.value, st)
            else:
                raise Unsupported(e, "only plain {...} parts are supported in this text")
            out = z3.Concat(out, more)
        return out

    def written_out(self, v: Value, at: ast.AST, st: State) -> z3.SeqRef:
        e = self.look(v, st)
        if v.t == STR:
            return e
        if v.t == INT:
            return z3.If(e < 0, z3.Concat(text("-"), z3.IntToStr(-e)), z3.IntToStr(e))
        if v.t == BOOL:
            return z3.If(e, text("True"), text("False"))
        raise Unsupported(at, f"writing out a value of type {v.t} is not supported")

    # ---- items ----

    def cut(self, v: z3.ArithRef | None, n: z3.ArithRef, otherwise: z3.ArithRef) -> z3.ArithRef:
        """The place that an end of a slice means."""
        if v is None:
            return otherwise
        return z3.If(v < 0, at_least(v + n, z3.IntVal(0)), z3.If(v > n, n, v))

    def path(self, x: ast.expr, st: State) -> tuple[Ref, list[Step], Type] | None:
        """For `grid[i]` or `shop.stock`: what has a name, the places to go through from there, and what is at the end."""
        if isinstance(x, ast.Attribute):
            if isinstance(x.value, ast.Name) and isinstance(v := self.holder(x, st), Ref):
                found: tuple[Ref, list[Step], Type] | None = (v, [], v.t)
            else:
                found = self.path(x.value, st)
            if not found or found[2].kind != "object" or x.attr not in found[2].fields:
                return None
            root, steps, t = found
            i = t.fields.index(x.attr)
            return root, [*steps, (t, i)], t.args[i]
        if not isinstance(x, ast.Subscript) or isinstance(x.slice, ast.Slice):
            v = self.ev(x, st) if isinstance(x, ast.Name) else None
            return (v, [], v.t) if isinstance(v, Ref) else None
        found = self.path(x.value, st)
        if not found or found[2].kind not in ("list", "dict"):
            return None
        root, steps, t = found
        before = self.look(root, st)
        k = self.plain(x.slice, INT if t.kind == "list" else t.args[0], st)
        if steps and not self.look(root, st).eq(before):
            raise Unsupported(x, f"the place `{ast.unparse(x.slice)}` changes `{ast.unparse(x.value)}` as well; work it out first")
        now = self.inside(self.look(root, st), steps)
        if t.kind == "list":
            k = self.place(x, k, t, size(t, now), st)
        else:
            self.prove("key", f"{ast.unparse(x.slice)} is in {ast.unparse(x.value)}", x, part(t, now, 0)[k], st)
        return root, [*steps, (t, k)], t.args[-1]

    def inside(self, e: z3.ExprRef, steps: list[Step]) -> z3.ExprRef:
        for t, k in steps:
            e = part(t, e, k) if isinstance(k, int) else part(t, e, 0 if t.kind == "list" else 1)[k]
        return e

    def rebuilt(self, e: z3.ExprRef, steps: list[Step], new: z3.ExprRef) -> z3.ExprRef:
        """The outer list with another one in this place."""
        if not steps:
            return new
        (t, k), *rest = steps
        if isinstance(k, int):
            parts = [part(t, e, i) for i in range(len(t.args))]
            parts[k] = self.rebuilt(parts[k], rest, new)
            return make(t, *parts)
        items = part(t, e, 0 if t.kind == "list" else 1)
        items = z3.Store(items, k, self.rebuilt(items[k], rest, new))
        return make(t, items, size(t, e)) if t.kind == "list" else make(t, part(t, e, 0), items, size(t, e))

    @contextmanager
    def within(self, x: ast.expr, at: ast.AST, st: State) -> Iterator[Ref]:
        """An inner list, dict or set such as `grid[i]`, to be changed as if it had a name of its own.

        Where lists can change, nothing puts one into two places, so no other name sees this.
        """
        self.code(at, "change anything")
        found = self.path(x, st)
        if not found or found[2].kind not in CHANGING:
            raise Unsupported(at, f"this can only change something that has a name, or that is in a list, dict or object with a name: {ast.unparse(at)}")
        root, steps, t = found
        self.held(root, at, self.field(steps))
        before = self.look(root, st)
        was = self.inside(before, steps)
        inner = self.keep(t, was, st)
        self.part_of[inner.id], self.part_in[inner.id] = root.id, self.field(steps)
        yield inner
        new = st.heap.pop(inner.id)
        if not self.look(root, st).eq(before):
            raise Unsupported(at, f"the values used here change `{ast.unparse(x)}` as well; work them out first")
        if not new.eq(was) or inner.id in self.swapped:
            self.write(root, self.rebuilt(before, steps, new), at, st)

    def field(self, steps: list[Step]) -> int | None:
        return k if steps and isinstance(k := steps[0][1], int) else None

    def once(self, place: ast.expr, at: ast.AST) -> None:
        """A place that is looked at twice here, though Python works it out once, must not do anything else."""
        if any(isinstance(n, (ast.Call, ast.Await)) and not (isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("len", "abs", "min", "max")) for n in ast.walk(place)):
            raise Unsupported(at, f"work out the place first: {ast.unparse(at)}")

    def held(self, root: Ref, at: ast.AST, field: int | None = None) -> None:
        """What is inside this is about to change, so nothing may still be holding a part of it as it was."""
        if self.views:
            raise Unsupported(at, f"this changes a list, dict or set that this statement may also use as it was; do it in a statement of its own: {ast.unparse(at)}")
        if any(i == -1 or (i == root.id and (field is None or f is None or f == field)) for i, f in self.going):
            raise Unsupported(at, "this changes the list, dict or set that the loop goes through")

    def root(self, x: ast.expr, st: State) -> tuple[int, int | None] | None:
        """Which list or object with a name this is a part of, and of which field if it is an object."""
        last = x
        while isinstance(x, ast.Attribute) or (isinstance(x, ast.Subscript) and not isinstance(x.slice, ast.Slice)):
            last, x = x, x.value
        v = st.env.get(x.id) if isinstance(x, ast.Name) else None
        if not isinstance(v, Ref):
            return None
        return v.id, v.t.fields.index(last.attr) if isinstance(last, ast.Attribute) and last.attr in v.t.fields else None

    def taken(self, e: ast.Subscript, st: State) -> Value:
        v = self.ev(e.value, st)
        if v.t.kind == "optional":
            v = self.fit(v, v.t.args[0], e.value, st)
        if isinstance(e.slice, ast.Slice):
            if e.slice.step is not None or (v.t != STR and v.t.kind != "list"):
                raise Unsupported(e, f"this slice is not supported: {ast.unparse(e)}")
            ends = [None if x is None else self.plain(x, INT, st) for x in (e.slice.lower, e.slice.upper)]
            # Only now, since working out the ends may have changed the list.
            now = self.look(v, st)
            n = size(v.t, now)
            low, high = self.cut(ends[0], n, z3.IntVal(0)), self.cut(ends[1], n, n)
            length = at_least(high - low, z3.IntVal(0))
            if v.t == STR:
                return V(STR, z3.SubString(now, low, length))
            return V(v.t, self.lined(v.t, length, lambda i: part(v.t, now, 0)[i + low]), self.lent(v))
        if v.t.kind == "tuple":
            i = self.ev(e.slice, st)
            if not isinstance(i, V) or i.written is None or not -len(v.t.args) <= i.written < len(v.t.args):
                raise Unsupported(e, "an item of a tuple needs a fixed number that is in the tuple")
            k = i.written % len(v.t.args)
            return V(v.t.args[k], part(v.t, self.look(v, st), k), changeable(v.t.args[k]))
        if v.t.kind == "dict":
            k = self.plain(e.slice, v.t.args[0], st)
            now = self.look(v, st)
            self.prove("key", f"{ast.unparse(e.slice)} is in {ast.unparse(e.value)}", e, part(v.t, now, 0)[k], st)
            return V(v.t.args[1], part(v.t, now, 1)[k], changeable(v.t.args[1]))
        if v.t != STR and v.t.kind != "list":
            raise Unsupported(e, f"{v.t} has no items to take: {ast.unparse(e)}")
        i = self.plain(e.slice, INT, st)
        now = self.look(v, st)
        return self.item(v.t, now, self.place(e, i, v.t, size(v.t, now), st))

    def place(self, e: ast.Subscript, i: z3.ArithRef, t: Type, n: z3.ArithRef, st: State) -> z3.ArithRef:
        self.prove("index", f"{ast.unparse(e)} is in the {'text' if t == STR else 'list'}", e, z3.And(-n <= i, i < n), st)
        return z3.simplify(z3.If(i < 0, i + n, i)) if z3.is_int_value(i) else z3.If(i < 0, i + n, i)

    def item(self, t: Type, e: z3.ExprRef, i: z3.ArithRef) -> V:
        return V(STR, z3.SubString(e, i, 1)) if t == STR else V(t.args[0], part(t, e, 0)[i], changeable(t.args[0]))

    def lined(self, t: Type, n: z3.ArithRef, get: Callable[[z3.ArithRef], z3.ExprRef]) -> z3.ExprRef:
        """A new list with an item for each place."""
        i = z3.Int(self.names("i"))
        return make(t, z3.Lambda([i], get(i)), n)

    def display(self, e: ast.List | ast.Set | ast.Dict | ast.Tuple, st: State, hint: Type | None) -> Value:
        if hint and hint.kind == "optional":
            hint = hint.args[0]
        if isinstance(e, ast.Tuple):
            hints = hint.args if hint and hint.kind == "tuple" and len(hint.args) == len(e.elts) else (None,) * len(e.elts)
            vs = []
            for x, h in zip(e.elts, hints):
                v = self.ev(x, st, h)
                vs.append(self.placed(self.fit(v, h, x, st) if h else v, x, st))
            if len(vs) < 2 or any(v.t == NONE for v in vs):
                raise Unsupported(e, f"this tuple is not supported here: {ast.unparse(e)}")
            t = Type("tuple", tuple(v.t for v in vs))
            return V(t, make(t, *[v.e for v in vs]), any(v.inner for v in vs))
        if isinstance(e, ast.Dict):
            inner = hint.args if hint and hint.kind == "dict" else (None, None)
            k, w, inside = inner[0], inner[1], False
            pairs = []
            for x, y in zip(e.keys, e.values):
                if x is None:
                    raise Unsupported(e, "** is not supported in a dict")
                a = self.ev(x, st, k)
                b = self.ev(y, st, w)
                k, w = k or a.t, w or b.t
                b = self.placed(self.fit(b, w, y, st), y, st)
                inside |= b.inner
                pairs.append((self.look(self.fit(a, k, x, st), st), b.e))
            if k is None or w is None:
                raise Unsupported(e, "give this empty dict a type, as in `d: dict[str, int] = {}`")
            if not can_be_key(k) or w == NONE:
                raise Unsupported(e, f"a dict from {k} to {w} is not supported")
            t = Type("dict", (k, w))
            now = make(t, z3.K(sort(k), z3.BoolVal(False)), self.any_array(k, w), z3.IntVal(0))
            for a, b in pairs:
                now = self.with_key(t, now, a, b)
            return V(t, now, inside)
        kind = "set" if isinstance(e, ast.Set) else "list"
        want = hint.args[0] if hint and hint.kind == kind else None
        items, inside = [], False
        for x in e.elts:
            v = self.ev(x, st, want)
            want = want or v.t
            w = self.placed(self.fit(v, want, x, st), x, st)
            inside |= w.inner
            items.append(w.e)
        if want is None:
            raise Unsupported(e, "give this empty list a type, as in `out: list[int] = []`")
        if want == NONE or (kind == "set" and not can_be_key(want)):
            raise Unsupported(e, f"a {kind} of {want} is not supported")
        t = Type(kind, (want,))
        if kind == "set":
            now = make(t, z3.K(sort(want), z3.BoolVal(False)), z3.IntVal(0))
            for x in items:
                now = self.with_key(t, now, x)
            return V(t, now)
        a = self.any_array(INT, want)
        for i, x in enumerate(items):
            a = z3.Store(a, i, x)
        return V(t, make(t, a, z3.IntVal(len(items))), inside)

    def any_array(self, k: Type, v: Type) -> z3.ArrayRef:
        return z3.Const(self.names("any"), z3.ArraySort(sort(k), sort(v)))

    def with_key(self, t: Type, e: z3.ExprRef, k: z3.ExprRef, v: z3.ExprRef | None = None) -> z3.ExprRef:
        has, n = part(t, e, 0), size(t, e)
        rest = [z3.Store(part(t, e, 1), k, v)] if v is not None else []
        return make(t, z3.Store(has, k, z3.BoolVal(True)), *rest, z3.If(has[k], n, n + 1))

    def without_key(self, t: Type, e: z3.ExprRef, k: z3.ExprRef) -> z3.ExprRef:
        has, n = part(t, e, 0), size(t, e)
        rest = [part(t, e, 1)] if t.kind == "dict" else []
        return make(t, z3.Store(has, k, z3.BoolVal(False)), *rest, z3.If(has[k], n - 1, n))

    def mapped(self, e: ast.ListComp, st: State) -> Value:
        if len(e.generators) != 1 or e.generators[0].ifs or e.generators[0].is_async:
            raise Unsupported(e, "only [... for x in xs] is supported, without `if`")
        s = self.span(e.generators[0].target, e.generators[0].iter, st)
        n = at_least(s.high - s.low, z3.IntVal(0))
        i = z3.Int(self.names("i"))
        env, self.pure = st.env, self.pure + 1
        st.env = {**env, **self.round(s, i)}
        try:
            with self.under(z3.And(s.low <= i, i < s.high), st, e):
                v = self.placed(self.ev(e.elt, st), e.elt, st)
        finally:
            self.pure -= 1
            st.env = env
        if v.t == NONE or (v.inner and self.tracking and not self.pure):
            raise Unsupported(e, f"this list is not supported: {ast.unparse(e)}")
        # Every place gets the same one.
        self.new &= not v.inner
        t = Type("list", (v.t,))
        return V(t, self.lined(t, n, lambda j: z3.substitute(v.e, (i, j + s.low))), v.inner)

    # ---- going through things ----

    def round(self, s: Span, i: z3.ArithRef) -> dict[str, Value]:
        return ({s.counter: V(INT, i)} if s.counter else {}) | ({s.item: s.get(i)} if s.item and s.get else {}) | ({s.also: s.get_also(i)} if s.also and s.get_also else {})

    def span(self, target: ast.expr, x: ast.expr, st: State) -> Span:
        if isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id in ("range", "enumerate"):
            name = x.func.id
            self.builtin(x, name, st)
            if name == "range" and isinstance(target, ast.Name) and 1 <= len(x.args) <= 2 and not x.keywords:
                vs = [self.plain(a, INT, st) for a in x.args]
                return Span(vs[0], vs[1], target.id) if len(vs) == 2 else Span(z3.IntVal(0), vs[0], target.id)
            if name == "enumerate" and isinstance(target, ast.Tuple) and len(target.elts) == 2 and all(isinstance(t, ast.Name) for t in target.elts) and len(x.args) == 1 and not x.keywords:
                i, item = (t.id for t in target.elts if isinstance(t, ast.Name))
                if i == item:
                    raise Unsupported(target, "these need two names")
                s = self.through(item, x.args[0], st)
                s.counter = i
                return s
        elif isinstance(x, ast.Call) and isinstance(x.func, ast.Attribute) and x.func.attr in ("keys", "values", "items") and not x.args and not x.keywords:
            return self.entries(target, x.func.attr, x.func.value, st)
        elif isinstance(target, ast.Name):
            return self.through(target.id, x, st)
        raise Unsupported(x, f"only range(n), range(a, b), enumerate(xs), lists, texts, dicts and sets can be gone through: {ast.unparse(x)}")

    def entries(self, target: ast.expr, what: str, x: ast.expr, st: State) -> Span:
        """`for k in d.keys()`, `for v in d.values()` and `for k, v in d.items()`."""
        v = self.ev(x, st)
        names = [target] if what != "items" else target.elts if isinstance(target, ast.Tuple) else []
        ids = [n.id for n in names if isinstance(n, ast.Name)]
        if v.t.kind != "dict" or len(ids) != len(names) or len(ids) != (2 if what == "items" else 1) or len(set(ids)) != len(ids):
            raise Unsupported(x, f"this is not supported: for {ast.unparse(target)} in {ast.unparse(x)}.{what}()")
        now, order = self.look(v, st), self.ordered(v, x, st)
        t = order.t
        key = lambda i: part(t, order.e, 0)[i]  # noqa: E731
        value = lambda i: V(v.t.args[1], part(v.t, now, 1)[key(i)], changeable(v.t.args[1]))  # noqa: E731
        s = Span(z3.IntVal(0), size(t, order.e), None, ids[0], value if what == "values" else lambda i: V(t.args[0], key(i)), self.root(x, st))
        s.loose = s.source is None and (changeable(v.t.args[1]) or (isinstance(v, V) and v.inner))
        if what == "items":
            s.also, s.get_also = ids[1], value
        return s

    def ordered(self, v: Value, at: ast.AST, st: State) -> V:
        """The keys of a dict or set as a list. Nothing is said about their order, only that each is there once."""
        # In a contract, the order would have to be the same each time the contract is read.
        self.code(at, "depend on the order of a dict or set; use all(...) or any(...) over it")
        now, t = self.look(v, st), Type("list", (v.t.args[0],))
        e = self.fresh("order", t, st)
        items, n, has = part(t, e, 0), size(t, e), part(v.t, now, 0)
        i, j, k = z3.Int(self.names("i")), z3.Int(self.names("j")), z3.Const(self.names("k"), sort(v.t.args[0]))
        st.facts += [
            n == size(v.t, now),
            z3.ForAll([i], z3.Implies(z3.And(0 <= i, i < n), has[items[i]])),
            z3.ForAll([i, j], z3.Implies(z3.And(0 <= i, i < j, j < n), items[i] != items[j])),
            z3.ForAll([k], z3.Implies(has[k], z3.Exists([i], z3.And(0 <= i, i < n, items[i] == k)))),
        ]
        # Python picks the order, so an example may not be what a real run does.
        st.abstract = True
        return V(t, e)

    def through(self, name: str, x: ast.expr, st: State) -> Span:
        v = self.ev(x, st)
        if v.t.kind == "optional":
            v = self.fit(v, v.t.args[0], x, st)
        if v.t.kind in ("dict", "set"):
            order = self.ordered(v, x, st)
            s = Span(z3.IntVal(0), size(order.t, order.e), None, name, lambda i: self.item(order.t, order.e, i), self.root(x, st))
            s.loose = s.source is None and isinstance(v, V) and v.inner
            return s
        if v.t != STR and v.t.kind != "list":
            raise Unsupported(x, f"going through a {v.t} is not supported here")
        now = self.look(v, st)
        s = Span(z3.IntVal(0), size(v.t, now), None, name, lambda i: self.item(v.t, now, i), self.root(x, st))
        # The items of `grid[1:]` are lists that `grid` has too, and `grid[1:][0]` is one of them.
        s.loose = s.source is None and isinstance(v, V) and v.inner
        return s

    def quantified(self, every: bool, x: ast.expr, st: State) -> z3.BoolRef:
        if not isinstance(x, ast.GeneratorExp):
            raise Unsupported(x, "write it as all(... for i in range(...))")
        targets = [n.id for g in x.generators for n in ast.walk(g.target) if isinstance(n, ast.Name)]
        if len(set(targets)) != len(targets):
            raise Unsupported(x, "each `for` needs variables of its own")
        self.pure += 1
        try:
            return self.each(every, x, x.generators, st)
        finally:
            self.pure -= 1

    def each(self, every: bool, x: ast.GeneratorExp, generators: list[ast.comprehension], st: State) -> z3.BoolRef:
        if not generators:
            return self.truth(x.elt, st)
        g = generators[0]
        if g.is_async:
            raise Unsupported(x, "async is not supported")
        # All the variables belong to the whole expression, so a later one has no value yet, whatever it is outside.
        later = {n.id for c in generators for n in ast.walk(c.target) if isinstance(n, ast.Name)}
        counted = isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id in ("range", "enumerate")
        source = None if counted or not isinstance(g.target, ast.Name) else self.ev(g.iter, st)
        if source is not None and source.t.kind in ("dict", "set"):
            now = self.look(source, st)
            i = z3.Const(self.names("k"), sort(source.t.args[0]))
            inside, new = part(source.t, now, 0)[i], {g.target.id: V(source.t.args[0], i)}
        else:
            s = self.span(g.target, g.iter, st)
            i = z3.Int(self.names("i"))
            inside, new = z3.And(s.low <= i, i < s.high), self.round(s, i)
        env, known = st.env, len(st.facts)
        st.env = {**{n: v for n, v in env.items() if n not in later}, **new}
        try:
            with self.under(inside, st, x):
                kept = self.both(ast.And(), g.ifs, st) if g.ifs else z3.BoolVal(True)
                with self.under(kept, st, x):
                    holds = self.each(every, x, generators[1:], st)
        finally:
            st.env = env
        if self.quiet:
            # Reading this contract cannot fail, whichever one it is at, not only for the one looked at here.
            st.facts[known:] = [z3.ForAll([i], x) for x in st.facts[known:]]
        inside = z3.And(inside, kept)
        return z3.ForAll([i], z3.Implies(inside, holds)) if every else z3.Exists([i], z3.And(inside, holds))

    # ---- operators ----

    def both(self, op: ast.boolop, values: list[ast.expr], st: State, strict: bool = False) -> z3.BoolRef:
        # As a value, `a or b` is one of the two, so it is only a bool if both are.
        a = self.plain(values[0], BOOL, st) if strict else self.truth(values[0], st)
        if len(values) == 1:
            return a
        is_and = isinstance(op, ast.And)
        with self.under(a if is_and else z3.Not(a), st, values[1]):
            b = self.both(op, values[1:], st, strict)
        return z3.And(a, b) if is_and else z3.Or(a, b)

    def binary(self, e: ast.BinOp, st: State, hint: Type | None) -> Value:
        a = self.ev(e.left, st, hint)
        b = self.ev(e.right, st, hint or a.t)
        return self.operate(e, a, b, st)

    def operate(self, e: ast.BinOp, a: Value, b: Value, st: State) -> Value:
        if a.t.kind == "optional":
            a = self.fit(a, a.t.args[0], e.left, st)
        if b.t.kind == "optional":
            b = self.fit(b, b.t.args[0], e.right, st)
        a, b = self.same(a, b, e, st)
        x, y, t = self.look(a, st), self.look(b, st), a.t
        match e.op:
            case ast.Add() if t == STR:
                return V(STR, z3.Concat(x, y))
            case ast.Add() if t.kind == "list":
                n, xs, ys = size(t, x), part(t, x, 0), part(t, y, 0)
                return V(t, self.lined(t, n + size(t, y), lambda i: z3.If(i < n, xs[i], ys[i - n])), self.lent(a, b))
            case ast.Add() if t == INT:
                return V(INT, x + y)
            case ast.Sub() if t == INT:
                return V(INT, x - y)
            case ast.Pow() if t == INT and isinstance(b, V) and b.written in (1, 2, 3, 4):
                out = x
                for _ in range(b.written - 1):
                    out = out * x
                return V(INT, out)
            case ast.Mult() if t == INT:
                return V(INT, x * y)
            case ast.Add() if t == FLOAT:
                return V(FLOAT, z3.fpAdd(ROUND, x, y))
            case ast.Sub() if t == FLOAT:
                return V(FLOAT, z3.fpSub(ROUND, x, y))
            case ast.Mult() if t == FLOAT:
                return V(FLOAT, z3.fpMul(ROUND, x, y))
            case ast.Div() if t == FLOAT:
                self.prove("division", f"{ast.unparse(e.right)} is not 0", e, z3.Not(z3.fpIsZero(y)), st)
                return V(FLOAT, z3.fpDiv(ROUND, x, y))
            case ast.FloorDiv() | ast.Mod() if t == INT:
                self.prove("division", f"{ast.unparse(e.right)} is not 0", e, y != 0, st)
                # Python rounds down. Z3 does so only when dividing by a positive number.
                q = z3.If(y > 0, x / y, (-x) / (-y))
                return V(INT, q if isinstance(e.op, ast.FloorDiv) else x - y * q)
        raise Unsupported(e, f"this is not supported on {t}: {ast.unparse(e)}")

    def compare(self, e: ast.Compare, st: State) -> z3.BoolRef:
        def rest(a: Value, ops: list[ast.cmpop], rights: list[ast.expr]) -> z3.BoolRef:
            op = ops[0]
            b = self.ev(rights[0], st, a.t if not isinstance(op, (ast.In, ast.NotIn)) else Type("list", (a.t,)))
            r = self.related(e, op, a, b, st)
            if len(ops) == 1:
                return r
            # `a < b < c` does not look at c unless a < b.
            with self.under(r, st, e):
                more = rest(b, ops[1:], rights[1:])
            return z3.And(r, more)

        return rest(self.ev(e.left, st), e.ops, e.comparators)

    def related(self, e: ast.Compare, op: ast.cmpop, a: Value, b: Value, st: State) -> z3.BoolRef:
        if isinstance(op, (ast.Is, ast.IsNot)):
            if b.t != NONE:
                raise Unsupported(e, "`is` only works with None here")
            same = is_nothing(a.t, self.look(a, st)) if a.t.kind == "optional" else z3.BoolVal(a.t == NONE)
            return same if isinstance(op, ast.Is) else z3.Not(same)
        if isinstance(op, (ast.In, ast.NotIn)):
            found = self.member(e, a, b, st)
            return found if isinstance(op, ast.In) else z3.Not(found)
        if isinstance(op, (ast.Eq, ast.NotEq)):
            if NONE in (a.t, b.t):
                raise Unsupported(e, "compare with None by writing `is None` or `is not None`")
            a, b = self.same(a, b, e, st)
            if has_float(a.t) and a.t != FLOAT:
                raise Unsupported(e, "comparing values that hold floats is not supported, because nan is not equal to itself")
            same = self.equal(a, b, e, st)
            return same if isinstance(op, ast.Eq) else z3.Not(same)
        if a.t.kind == "optional":
            a = self.fit(a, a.t.args[0], e, st)
        if b.t.kind == "optional":
            b = self.fit(b, b.t.args[0], e, st)
        a, b = self.same(a, b, e, st)
        x, y = self.look(a, st), self.look(b, st)
        # Texts are compared character by character, by their numbers, as in Python.
        if a.t not in (INT, FLOAT, STR):
            raise Unsupported(e, f"this comparison is not supported on {a.t}: {ast.unparse(e)}")
        floats = a.t == FLOAT
        match op:
            case ast.Lt():
                return z3.fpLT(x, y) if floats else x < y
            case ast.LtE():
                return z3.fpLEQ(x, y) if floats else x <= y
            case ast.Gt():
                return z3.fpGT(x, y) if floats else x > y
            case ast.GtE():
                return z3.fpGEQ(x, y) if floats else x >= y
        raise Unsupported(e, f"this comparison is not supported: {ast.unparse(e)}")

    def member(self, e: ast.AST, a: Value, b: Value, st: State) -> z3.BoolRef:
        now = self.look(b, st)
        if b.t == STR:
            return z3.Contains(now, self.look(self.fit(a, STR, e, st), st))
        if b.t.kind in ("dict", "set") and a.t.kind == "optional" and a.t.args[0] == b.t.args[0]:
            # None is never one of the keys.
            x = self.look(a, st)
            return z3.And(z3.Not(is_nothing(a.t, x)), part(b.t, now, 0)[payload(a.t, x)])
        if b.t.kind in ("dict", "set"):
            return part(b.t, now, 0)[self.look(self.fit(a, b.t.args[0], e, st), st)]
        if b.t.kind == "list" and not has_float(b.t):
            i = z3.Int(self.names("i"))
            return z3.Exists([i], z3.And(0 <= i, i < size(b.t, now), self.equal(self.item(b.t, now, i), a, e, st)))
        raise Unsupported(e, f"`in` is not supported on {b.t}")

    # ---- calls ----

    def call(self, name: str, e: ast.Call, st: State, hint: Type | None) -> Value:
        if name in CONTRACTS:
            raise Unsupported(e, f"{name}(...) must be a statement of its own")
        if name in st.env and (v := st.env[name]).t.kind == "call":
            return self.ask(v, e, st)
        if name in st.inner:
            raise Unsupported(e, f"`{name}` is a function inside this one, which can only be returned or given to another function")
        if name in self.local or name in st.env:
            raise Unsupported(e, f"`{name}` is a variable here")
        if name == "old":
            return self.before(e, st, hint)
        if name in BUILTINS:
            return self.built_in(name, e, st, hint)
        if name in self.m.records:
            return self.construct(self.m.records[name], self.m.defaults[name], e, st, hint)
        g = self.m.functions.get(name)
        if not g:
            bad = self.m.reports[name].message if name in self.m.reports else self.m.unknown.get(name) or self.m.unread.get(name)
            raise Unsupported(e, f"`{name}` cannot be used: {bad}" if bad else f"`{name}` has no contract that is known here")
        self.code(e, f"call `{name}`")
        return self.apply(name, g, e, st)

    def ask(self, f: Value, e: ast.Call, st: State) -> V:
        """Call a function that was given as an argument. All that is known of it is that it gives an answer for every value."""
        *takes, gives = f.t.args
        if e.keywords or len(e.args) != len(takes) or any(isinstance(x, ast.Starred) for x in e.args):
            raise Unsupported(e, f"this function takes {len(takes)} value{'s' if len(takes) > 1 else ''}, by place: {ast.unparse(e)}")
        return V(gives, z3.Select(self.look(f, st), *[self.plain(x, t, st) for x, t in zip(e.args, takes)]))

    def from_asyncio(self, x: ast.expr, name: str, st: State) -> bool:
        """Whether this calls `asyncio.sleep` or the like."""
        if any(isinstance(n, ast.Attribute) and not isinstance(n.ctx, ast.Load) and isinstance(n.value, ast.Name) and n.value.id == "asyncio" for n in ast.walk(self.m.tree)):
            return False
        return self.imported(x, "asyncio", name, st, by_name=False)

    def imported(self, x: ast.expr, file: str, name: str, st: State, by_name: bool = True) -> bool:
        """Whether this calls `file.name(...)`, which belongs to Python."""
        if not isinstance(x, ast.Call):
            return False
        if by_name and isinstance(x.func, ast.Name) and x.func.id == name:
            return name not in self.local | st.env.keys() and self.m.comes_from(name, file)
        return ast.unparse(x.func) == f"{file}.{name}" and file not in self.local | st.env.keys() and self.m.bound[file] == 1 and any(isinstance(s, ast.Import) and any(a.name == file and not a.asname for a in s.names) for s in self.m.tree.body)

    # The calls that are waited for.
    waiting: tuple[ast.expr, ...] = ()

    def wait(self, e: ast.Await, st: State) -> Value:
        """`await`. Nothing that this function knows changes in the meantime, since async functions share nothing that can."""
        self.code(e, "wait for anything")
        x = e.value
        if self.from_asyncio(x, "sleep", st):
            assert isinstance(x, ast.Call)
            if len(x.args) != 1 or x.keywords:
                raise Unsupported(e, "asyncio.sleep takes one number here")
            v = self.number(x.args[0], st)
            limit = 366 * 24 * 60 * 60
            self.prove("requires", f"asyncio.sleep gets a number that is at most a year: {ast.unparse(x.args[0])}", e, z3.fpLEQ(v.e, z3.FPVal(limit, z3.Float64())) if v.t == FLOAT else v.e <= limit, st)
            return NOTHING
        if self.from_asyncio(x, "gather", st):
            vs = self.gathered(e, st)
            if len({v.t for v in vs}) != 1 or vs[0].t == NONE:
                raise Unsupported(e, "take the results of asyncio.gather apart, as in `a, b = await asyncio.gather(...)`, since they are not of one type")
            t = Type("list", (vs[0].t,))
            items = self.any_array(INT, vs[0].t)
            inside = False
            for i, v in enumerate(vs):
                w = self.placed(v, e, st)
                items, inside = z3.Store(items, i, w.e), inside or w.inner
            return V(t, make(t, items, z3.IntVal(len(vs))), inside)
        return self.waited(x, e, st)

    def waited(self, x: ast.expr, at: ast.AST, st: State) -> Value:
        if not isinstance(x, ast.Call):
            raise Unsupported(at, f"only calls of async functions with a contract can be waited for, and asyncio.sleep and asyncio.gather: {ast.unparse(at)}")
        before, self.waiting = self.waiting, (*self.waiting, x)
        try:
            v = self.ev(x, st)
        finally:
            self.waiting = before
        if x not in self.found_waiting:
            raise Unsupported(at, f"this is not a call of an async function with a contract: {ast.unparse(x)}")
        return v

    def gathered(self, e: ast.Await, st: State) -> list[Value]:
        """The results of tasks that run at the same time. Whichever goes first, they cannot see each other."""
        x = e.value
        assert isinstance(x, ast.Call)
        if x.keywords or not x.args:
            raise Unsupported(e, "asyncio.gather takes one or more calls here, and nothing else")
        self.together = True
        try:
            return [self.waited(a, e, st) for a in x.args]
        finally:
            self.together = False

    # Set while going through what `asyncio.gather` gets.
    together = False

    def elsewhere(self, e: ast.Attribute, st: State) -> str | None:
        """The name of something in another file, such as `prices.total`, unless `prices` is a variable here."""
        name = dotted(e)
        if name is None or (first := name.split(".")[0]) in self.local or first in st.env:
            return None
        return name if name in self.m.functions or name in self.m.records or name in self.m.unknown else None

    def apply(self, name: str, g: Function, e: ast.Call, st: State, this: ast.expr | None = None) -> Value:
        raise NotImplementedError

    def before(self, e: ast.Call, st: State, hint: Type | None) -> Value:
        self.m.contract_name(e, "old", self.f) if self.m is self.f.home else None
        if len(e.args) != 1 or e.keywords or st.old is None or not self.pure:
            raise Unsupported(e, "old(...) takes one value, inside ensures(...) or invariant(...)")
        if self.running:
            v = self.ev(e.args[0], st, hint)
            return V(v.t, self.look(v, st), True)
        for n in ast.walk(e.args[0]):
            if self.invariant and isinstance(n, ast.Name) and n.id in self.reassigned:
                raise Unsupported(e, f"`{n.id}` is given another value in this function, so old({n.id}) is not clear; use another variable")
        heap, old = st.heap, st.old
        st.heap, st.old = old, None
        try:
            v = self.ev(e.args[0], st, hint)
            return V(v.t, self.look(v, st), True)
        finally:
            st.heap, st.old = heap, old

    reassigned: set[str] = set()
    # Set while reading an invariant.
    invariant = False
    # Set while reading an invariant the way Python does when the loop runs: there, old(x) is x as it is at that moment.
    running = False

    def arguments(self, order: list[str], positional: int, only: set[str], e: ast.Call, what: str) -> dict[str, ast.expr]:
        """Which argument goes where. `positional` of them can be given by place, and those in `only` not by name."""
        if len(e.args) > positional or any(isinstance(x, ast.Starred) for x in e.args) or any(k.arg is None for k in e.keywords):
            raise Unsupported(e, f"these are not the arguments of {what}: {ast.unparse(e)}")
        given = dict(zip(order, e.args))
        for k in e.keywords:
            if k.arg in given or k.arg not in order or k.arg in only:
                raise Unsupported(e, f"{what} cannot take {k.arg} here")
            given[k.arg] = k.value
        return given

    def construct(self, t: Type, defaults: dict[str, ast.expr], e: ast.Call, st: State, hint: Type | None = None) -> Value:
        if not t.alike:
            return self.made(t, e, st, hint)
        given = self.arguments(list(t.fields), len(t.fields), set(), e, t.name)
        known = self.used_for(t, hint, e)
        wants = dict(zip(t.fields, t.args))
        values, inside = {}, False
        for f, x in given.items():
            want = swap(wants[f], known)
            v = self.ev(x, st, None if self.open(wants[f], t, known) else want)
            learn(wants[f], v.t, known)
            if self.open(wants[f], t, known):
                raise Unsupported(x, self.unclear(t))
            w = self.placed(self.fit(v, swap(wants[f], known), x, st), x, st)
            values[f] = w.e
            inside |= w.inner
        if any(v not in known for v in t.given):
            raise Unsupported(e, self.unclear(t))
        out = self.m.filled(t, known, e)
        for f, want in zip(out.fields, out.args):
            if f not in values:
                if f not in defaults:
                    raise Unsupported(e, f"{t.name} also needs {f}")
                values[f] = self.plain(defaults[f], want, st)
        return V(out, make(out, *[values[f] for f in t.fields]), inside)

    def made(self, t: Type, e: ast.Call, st: State, hint: Type | None) -> Value:
        """An object of a class with an `__init__` of its own, which is called like any other method."""
        self.code(e, f"make a {t.name}")
        known = self.used_for(t, hint, e)
        if any(v not in known for v in t.given):
            raise Unsupported(e, self.unclear(t))
        g = self.own(t, "__init__")
        if isinstance(g, str):
            raise Unsupported(e, g)
        t = self.m.filled(t, known, e)
        new = self.keep(t, self.fresh(t.name, t, st), st)
        self.making.add(new.id)
        name = f"new {t.name}"
        before = st.env.get(name)
        st.env[name] = new
        try:
            self.apply(t.name, g, e, st, ast.copy_location(ast.Name(name, ast.Load()), e))
        finally:
            del st.env[name]
            if before:
                st.env[name] = before
        return V(t, st.heap.pop(new.id))

    def above(self, e: ast.Call, f: ast.Attribute, st: State) -> Value:
        """`super().pay(...)`: the method as the class above this one has it, on the same object."""
        this = next(iter(self.f.params), "")
        call = f.value
        assert isinstance(call, ast.Call)
        self.builtin(e, "super", st)
        self.code(e, "use `super()`")
        if call.args or call.keywords or not self.f.where or this in self.reassigned or self.slots():
            raise Unsupported(e, "`super()` is only supported in methods, without arguments, where self keeps its value and the class has no slots")
        line = [c.name for c in self.m.line(self.f.params[this].name)]
        rest = line[line.index(self.f.where) + 1 :]
        home = next((c for c in self.m.line(rest[0]) if any(isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef)) and s.name == f.attr for s in c.body)), None) if rest else None
        if not home:
            if f.attr == "__init__" and not e.args and not e.keywords and not self.f.params[this].alike:
                # That of `object`, which does nothing.
                return NOTHING
            raise Unsupported(e, f"no class above this one has `{f.attr}`")
        own = self.own(self.f.params[this], f.attr)
        g = own if isinstance(own, Function) and own.where == home.name else self.own(self.f.params[this], f"{home.name}.{f.attr}")
        if isinstance(g, str):
            raise Unsupported(e, g)
        if f.attr == "__exit__":
            raise Unsupported(e, "`super().__exit__` is not supported")
        return self.apply(g.name, g, e, st, ast.copy_location(ast.Name(this, ast.Load()), f))

    def slots(self) -> bool:
        """With `slots=True`, Python makes the class once more, and `super()` still looks for the first one."""
        return any(isinstance(d, ast.Call) and any(k.arg == "slots" for k in d.keywords) for c in self.m.line(self.f.where) for d in c.decorator_list)

    def open(self, want: Type, t: Type, known: Known) -> bool:
        """Whether this still depends on what the generic class `t` is used for."""
        return (want in t.given and want not in known) or any(self.open(a, t, known) for a in (*want.args, *want.given))

    def unclear(self, t: Type) -> str:
        return f"what this {t.name} is used for is not clear; say it, as in {t.name}[{', '.join(['int'] * len(t.given))}](...), or give the variable a type"

    def used_for(self, t: Type, hint: Type | None, e: ast.Call) -> Known:
        """What is known of that before the arguments: from `Stack[int](...)`, or from the type that is wanted."""
        if isinstance(e.func, ast.Subscript):
            hint = self.m.type(e.func, e, self.f.names)
        elif hint and hint.kind == "optional":
            hint = hint.args[0]
        return dict(zip(t.given, hint.given)) if hint and hint.key == t.key else {}

    def built_in(self, name: str, e: ast.Call, st: State, hint: Type | None) -> Value:
        self.builtin(e, name, st)
        if e.keywords or any(isinstance(a, ast.Starred) for a in e.args):
            raise Unsupported(e, f"this use of {name} is not supported")
        n = len(e.args)
        if name in ("all", "any") and n == 1:
            return V(BOOL, self.quantified(name == "all", e.args[0], st))
        if name == "len" and n == 1:
            v = self.ev(e.args[0], st)
            if v.t.kind == "optional":
                v = self.fit(v, v.t.args[0], e.args[0], st)
            if v.t == STR or v.t.kind in ("list", "dict", "set"):
                return V(INT, size(v.t, self.look(v, st)))
        elif name == "abs" and n == 1:
            v = self.number(e.args[0], st)
            return V(FLOAT, z3.fpAbs(v.e)) if v.t == FLOAT else V(INT, z3.If(v.e < 0, -v.e, v.e))
        elif name in ("min", "max") and n >= 2:
            vs = [self.number(a, st) for a in e.args]
            if len({v.t for v in vs}) > 1:
                raise Unsupported(e, f"{name} needs numbers of one type; write a float, such as 1.0")
            best = vs[0].e
            for v in vs[1:]:
                less = (lambda a, b: z3.fpLT(a, b)) if v.t == FLOAT else (lambda a, b: a < b)
                best = z3.If(less(v.e, best) if name == "min" else less(best, v.e), v.e, best)
            return V(vs[0].t, best)
        elif name == "str" and n == 1:
            return V(STR, self.written_out(self.ev(e.args[0], st), e.args[0], st))
        elif name in ("list", "dict", "set") and n == 0:
            empty = ast.copy_location(ast.List([], ast.Load()) if name == "list" else ast.Dict([], []), e)
            if name != "set":
                return self.ev(empty, st, hint)
            if hint and hint.kind == "optional":
                hint = hint.args[0]
            if hint and hint.kind == "set":
                return V(hint, make(hint, z3.K(sort(hint.args[0]), z3.BoolVal(False)), z3.IntVal(0)))
            raise Unsupported(e, "give this empty set a type, as in `s: set[int] = set()`")
        elif name in ("list", "dict", "set") and n == 1:
            v = self.ev(e.args[0], st, hint)
            if v.t.kind == "optional":
                v = self.fit(v, v.t.args[0], e.args[0], st)
            if v.t.kind == name:
                return V(v.t, self.look(v, st), self.lent(v))
            if name == "list" and v.t.kind in ("dict", "set"):
                return self.ordered(v, e, st)
        raise Unsupported(e, f"this use of {name} is not supported: {ast.unparse(e)}")

    # ---- methods ----

    def kind_at(self, x: ast.expr, st: State) -> Type | None:
        """The type of what is in a place such as `d[k]` or `shop.stock`."""
        if isinstance(x, ast.Name):
            return st.env[x.id].t if x.id in st.env else None
        t = self.kind_at(x.value, st) if isinstance(x, (ast.Subscript, ast.Attribute)) else None
        if t and isinstance(x, ast.Attribute):
            return t.args[t.fields.index(x.attr)] if x.attr in t.fields else None
        return t.args[-1] if t and t.kind in ("list", "dict") else None

    # Calls of `__exit__` that come from a `with`, and leave out what Python gives it.
    own_calls: set[ast.Call] = set()

    def own(self, t: Type, name: str) -> Function | str:
        """A method of a class, or why it cannot be used."""
        g = self.m.project.methods.get(t.key, {}).get(name)
        return g if isinstance(g, Function) else f"`{t}.{name}` cannot be used: {g}" if g else f"`{t}.{name}` has no contract that is known here"

    def own_method(self, e: ast.Call, f: ast.Attribute, v: Value, views: int, st: State) -> Value:
        """Call a method that a class has itself."""
        original = e
        if f.attr == "__exit__" and e not in self.own_calls:
            if [ast.unparse(a) for a in e.args] != ["None"] * 3 or e.keywords:
                raise Unsupported(e, f"`__exit__` can only be called with None three times: {ast.unparse(e)}")
            e = ast.copy_location(ast.Call(e.func, [], []), e)
        if f.attr == "__exit__" and (was := self.stays.get(original)) is not None and not self.look(v, st).eq(was):
            raise Unsupported(e, f"`{ast.unparse(f.value)}` is changed inside this `with`, so it may not be the same object at the end; give the object a name of its own")
        g = self.own(v.t, f.attr)
        if isinstance(g, str):
            raise Unsupported(e, g)
        self.code(e, f"call `{g.name}`")
        # The object has been worked out, and stands under the name that it is written as.
        name = ast.unparse(f.value)
        this, before = ast.copy_location(ast.Name(name, ast.Load()), f.value), st.env.get(name)
        try:
            if isinstance(v, V) and v.inner and next(iter(g.params)) in g.modifies:
                if g.raises:
                    raise Unsupported(e, f"{g.name} changes `{name}` and can raise an error, so `{name}` needs to be a variable or parameter here")
                self.once(f.value, e)
                # The object itself is not held any more, but what was looked at before it still is.
                self.views = views
                with self.within(f.value, e, st) as inner:
                    st.env[name] = inner
                    return self.apply(g.name, g, e, st, this)
            st.env[name] = v
            return self.apply(g.name, g, e, st, this)
        finally:
            if before is None:
                st.env.pop(name, None)
            else:
                st.env[name] = before

    def method(self, e: ast.Call, f: ast.Attribute, st: State) -> Value:
        views = self.views
        if is_super(f.value):
            return self.above(e, f, st)
        if (found := self.kind_at(f.value, st)) and found.fields:
            return self.own_method(e, f, self.ev(f.value, st), views, st)
        if e.keywords or any(isinstance(a, ast.Starred) for a in e.args):
            raise Unsupported(e, f"this call is not supported: {ast.unparse(e)}")
        if isinstance(f.value, (ast.Subscript, ast.Attribute)) and f.attr in {n for _, n in CHANGES} and (found := self.kind_at(f.value, st)) and found.kind not in ("record", "object"):
            with self.within(f.value, e, st) as inner:
                if (inner.t.kind, f.attr) not in CHANGES:
                    raise Unsupported(e, f"`.{f.attr}` is not supported on {inner.t}: {ast.unparse(e)}")
                return self.changing(e, inner, f.attr, e.args, st)
        v = self.ev(f.value, st)
        if v.t.kind == "optional":
            v = self.fit(v, v.t.args[0], f.value, st)
        if v.t.fields:
            return self.own_method(e, f, v, views, st)
        t, name, args = v.t, f.attr, e.args
        if t == STR and len(args) == 1 and name in ("startswith", "endswith", "find", "removeprefix", "removesuffix"):
            x = self.plain(args[0], STR, st)
            s = self.look(v, st)
            match name:
                case "startswith":
                    return V(BOOL, z3.PrefixOf(x, s))
                case "endswith":
                    return V(BOOL, z3.SuffixOf(x, s))
                case "find":
                    return V(INT, z3.IndexOf(s, x, 0))
                case "removeprefix":
                    return V(STR, z3.If(z3.PrefixOf(x, s), z3.SubString(s, z3.Length(x), z3.Length(s) - z3.Length(x)), s))
            return V(STR, z3.If(z3.SuffixOf(x, s), z3.SubString(s, 0, z3.Length(s) - z3.Length(x)), s))
        if t.kind in ("list", "dict", "set") and name == "copy" and not args:
            return V(t, self.look(v, st), self.lent(v))
        if t.kind == "dict" and name == "get" and len(args) in (1, 2) and not changeable(t.args[1]):
            k = self.plain(args[0], t.args[0], st)
            other = self.ev(args[1], st, t.args[1]) if len(args) == 2 else NOTHING
            now = self.look(v, st)
            inside, item = part(t, now, 0)[k], V(t.args[1], part(t, now, 1)[k])
            if t.args[1].kind == "optional" or (other.t != NONE and other.t.kind != "optional"):
                return self.either(inside, item, self.fit(other, t.args[1], e, st), e, st)
            to = Type("optional", (t.args[1],))
            return V(to, z3.If(inside, some(to, item.e), nothing(to) if other.t == NONE else self.look(self.fit(other, to, e, st), st)))
        if (t.kind, name) in CHANGES:
            if not isinstance(v, Ref):
                raise Unsupported(e, f"this changes something that has no name, or that also belongs to something else: {ast.unparse(e)}")
            self.code(e, "change anything")
            return self.changing(e, v, name, args, st)
        raise Unsupported(e, f"`.{name}` is not supported on {t}: {ast.unparse(e)}")

    def write(self, v: Ref, e: z3.ExprRef, at: ast.AST, st: State) -> None:
        """Change a list, dict or set, for every name it has."""
        if v.id in self.making:
            st.heap[v.id] = e
            return
        if not self.tracking:
            raise NeedsTracking
        for name, p in self.entry.items():
            if p == v and name not in self.f.modifies:
                raise Unsupported(at, f"this changes `{name}`, which callers would not expect; add modifies({name})")
        if v.id in self.foreign and not any(p == v for p in self.entry.values()):
            raise Unsupported(at, f"this may also belong to something else; make a copy first: {ast.unparse(at)}")
        st.heap[v.id] = e
        if v.t.kind in ("dict", "set"):
            st.facts += facts(v.t, e, self.names)

    def changing(self, e: ast.Call, v: Ref, name: str, args: list[ast.expr], st: State) -> Value:
        t, inner = v.t, v.t.args[0]
        if t.kind == "list":
            if name == "append" and len(args) == 1:
                x = self.placed(self.fit(self.ev(args[0], st, inner), inner, args[0], st), args[0], st)
                now = self.look(v, st)
                self.write(v, make(t, z3.Store(part(t, now, 0), size(t, now), x.e), size(t, now) + 1), e, st)
                return NOTHING
            if name == "extend" and len(args) == 1:
                self.extend(v, args[0], e, st)
                return NOTHING
            if name == "pop" and not args:
                now = self.look(v, st)
                n = size(t, now)
                self.prove("index", f"{ast.unparse(e.func.value)} is not empty" if isinstance(e.func, ast.Attribute) else "", e, n > 0, st)
                self.write(v, make(t, part(t, now, 0), n - 1), e, st)
                return V(inner, part(t, now, 0)[n - 1], changeable(inner))
            if name == "clear" and not args:
                self.write(v, make(t, self.any_array(INT, inner), z3.IntVal(0)), e, st)
                return NOTHING
        elif name == "clear" and not args:
            now = self.look(v, st)
            self.write(v, make(t, z3.K(sort(inner), z3.BoolVal(False)), *([part(t, now, 1)] if t.kind == "dict" else []), z3.IntVal(0)), e, st)
            return NOTHING
        elif len(args) == 1:
            k = self.plain(args[0], inner, st)
            now = self.look(v, st)
            if name == "add":
                self.write(v, self.with_key(t, now, k), e, st)
                return NOTHING
            if name != "discard":
                self.prove("key", f"{ast.unparse(args[0])} is in {ast.unparse(e.func.value) if isinstance(e.func, ast.Attribute) else ''}", e, part(t, now, 0)[k], st)
            self.write(v, self.without_key(t, now, k), e, st)
            if t.kind == "dict":
                return V(t.args[1], part(t, now, 1)[k], changeable(t.args[1]))
            return NOTHING
        raise Unsupported(e, f"this use of `.{name}` is not supported: {ast.unparse(e)}")

    def extend(self, v: Ref, x: ast.expr, at: ast.AST, st: State) -> None:
        t = v.t
        more = self.fit(self.ev(x, st, t), t, x, st)
        if changeable(t.args[0]):
            raise Unsupported(at, "adding lists of lists to another list is not supported")
        a, b = self.look(v, st), self.look(more, st)
        n, xs, ys = size(t, a), part(t, a, 0), part(t, b, 0)
        self.write(v, self.lined(t, n + size(t, b), lambda i: z3.If(i < n, xs[i], ys[i - n])), at, st)


CHANGES = {("list", n) for n in ("append", "extend", "pop", "clear")} | {("dict", n) for n in ("pop", "clear")} | {("set", n) for n in ("add", "discard", "remove", "clear")}
