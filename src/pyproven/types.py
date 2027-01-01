"""The types pyproven knows, and what the solver makes of them.

A list is an array with a size, a dict or set says which keys it has, and everything else is one plain value.
What is left past the end of a list or under a missing key means nothing, so values are compared with `equal`.
"""

from __future__ import annotations

import re
from collections.abc import Iterator
from dataclasses import dataclass, replace
from functools import lru_cache

import z3


@dataclass(frozen=True)
class Type:
    kind: str
    args: tuple[Type, ...] = ()
    name: str = ""
    fields: tuple[str, ...] = ()
    # The file of a class, since two files can have classes with the same name.
    home: str = ""
    # What a generic class is used for, such as the `int` of `Stack[int]`, or its own variables where it is defined.
    given: tuple[Type, ...] = ()
    # Whether `==` compares the fields of two objects. Without `@dataclass`, Python asks whether they are the same object.
    alike: bool = True

    @property
    def key(self) -> tuple[str, str]:
        """Which class this is, whatever it is used for."""
        return self.name, self.home

    def __str__(self) -> str:
        match self.kind:
            case "record" | "object" | "var":
                return self.name + (f"[{', '.join(map(str, self.given))}]" if self.given else "")
            case "call":
                return f"Callable[[{', '.join(map(str, self.args[:-1]))}], {self.args[-1]}]"
            case "optional":
                return f"{self.args[0]} | None"
            case "list" | "set" | "dict" | "tuple":
                return f"{self.kind}[{', '.join(map(str, self.args))}]"
        return self.kind


INT, BOOL, STR, FLOAT, NONE = (Type(k) for k in ("int", "bool", "str", "float", "None"))
PLAIN = (INT, BOOL, STR, FLOAT)
KEYS = (INT, BOOL, STR)
# What has an identity, so that every name for it sees its changes. An "object" is of a class whose fields can change, and a
# "record" of one whose fields cannot.
CHANGING = ("list", "dict", "set", "object")


def changeable(t: Type) -> bool:
    """Whether a value of this type is, or holds, something that can change."""
    return t.kind in CHANGING or any(map(changeable, t.args))


def has_float(t: Type) -> bool:
    return t == FLOAT or any(map(has_float, t.args))


def by_identity(t: Type) -> Type | None:
    """What is in this that Python only takes as equal to itself."""
    return t if not t.alike else next((x for a in t.args if (x := by_identity(a))), None)


def has_var(t: Type) -> bool:
    """Whether this says something about a type that is not known, such as the `T` of a generic function."""
    return t.kind == "var" or any(map(has_var, t.args)) or any(map(has_var, t.given))


def can_be_key(t: Type) -> bool:
    return t in KEYS or t.kind == "var"


def wrong_key(t: Type) -> Type | None:
    """A dict or set in this type with keys that are not supported."""
    return t if t.kind in ("dict", "set") and not can_be_key(t.args[0]) else next((x for a in t.args if (x := wrong_key(a))), None)


def var_as_key(t: Type) -> bool:
    return (t.kind in ("dict", "set") and has_var(t.args[0])) or any(map(var_as_key, t.args))


Known = dict[Type, Type]


def swap(t: Type, known: Known) -> Type:
    """The type with what is known put in for its variables."""
    return known.get(t, t) if t.kind == "var" else replace(t, args=tuple(swap(a, known) for a in t.args), given=tuple(swap(a, known) for a in t.given)) if has_var(t) else t


def learn(want: Type, got: Type, known: Known) -> None:
    """What the variables in `want` must be for a value of type `got`. Whether all of it fits is not looked at."""
    if want.kind == "var":
        known.setdefault(want, got)
    elif want.kind == "optional":
        if got != NONE:
            learn(want.args[0], got.args[0] if got.kind == "optional" else got, known)
    elif got.kind == "optional":
        learn(want, got.args[0], known)
    elif want.kind == got.kind and want.key == got.key and len(want.args) == len(got.args):
        for a, b in zip([*want.given, *want.args], [*got.given, *got.args]):
            learn(a, b, known)


@lru_cache(maxsize=None)
def sort(t: Type) -> z3.SortRef:
    match t.kind:
        case "int":
            return z3.IntSort()
        case "bool":
            return z3.BoolSort()
        case "str":
            return z3.StringSort()
        case "float":
            return z3.Float64()
        case "var":
            return z3.DeclareSort(f"{t.name}#{sort.cache_info().currsize}")
        case "call":
            return z3.ArraySort(*map(sort, t.args))
    d = z3.Datatype(f"{t}#{sort.cache_info().currsize}")
    if t.kind == "optional":
        d.declare("none")
        d.declare("some", ("value", sort(t.args[0])))
        return d.create()
    match t.kind:
        case "list":
            parts = [("items", z3.ArraySort(z3.IntSort(), sort(t.args[0]))), ("size", z3.IntSort())]
        case "set":
            parts = [("has", z3.ArraySort(sort(t.args[0]), z3.BoolSort())), ("size", z3.IntSort())]
        case "dict":
            parts = [("has", z3.ArraySort(sort(t.args[0]), z3.BoolSort())), ("values", z3.ArraySort(sort(t.args[0]), sort(t.args[1]))), ("size", z3.IntSort())]
        case _:
            parts = [(f"part{i}", sort(a)) for i, a in enumerate(t.args)]
    d.declare("make", *parts)
    return d.create()


def make(t: Type, *parts: z3.ExprRef) -> z3.ExprRef:
    return sort(t).constructor(0)(*parts)


def part(t: Type, e: z3.ExprRef, i: int) -> z3.ExprRef:
    """One part of a value. Taken straight out where it is known, so the solver sees arrays and numbers."""
    if z3.is_app(e) and e.decl() == sort(t).constructor(0):
        return e.arg(i)
    return sort(t).accessor(0, i)(e)


def size(t: Type, e: z3.ExprRef) -> z3.ArithRef:
    return z3.Length(e) if t == STR else part(t, e, 2 if t.kind == "dict" else 1)


def some(t: Type, e: z3.ExprRef) -> z3.ExprRef:
    return sort(t).constructor(1)(e)


def nothing(t: Type) -> z3.ExprRef:
    return sort(t).constructor(0)()


def is_nothing(t: Type, e: z3.ExprRef) -> z3.BoolRef:
    if z3.is_app(e) and e.decl() in (sort(t).constructor(0), sort(t).constructor(1)):
        return z3.BoolVal(e.decl() == sort(t).constructor(0))
    return sort(t).recognizer(0)(e)


def payload(t: Type, e: z3.ExprRef) -> z3.ExprRef:
    if z3.is_app(e) and e.decl() == sort(t).constructor(1):
        return e.arg(0)
    return sort(t).accessor(1, 0)(e)


def choose(c: z3.BoolRef, t: Type, a: z3.ExprRef, b: z3.ExprRef) -> z3.ExprRef:
    if a.eq(b):
        return a
    if t.kind in ("list", "dict", "set", "tuple", "record", "object"):
        return make(t, *[z3.If(c, part(t, a, i), part(t, b, i)) for i in range(sort(t).constructor(0).arity())])
    return z3.If(c, a, b)


class Names:
    """New names for the solver."""

    def __init__(self) -> None:
        self.count = 0

    def __call__(self, name: str) -> str:
        self.count += 1
        return f"{name}!{self.count}"


def fresh(name: str, t: Type, names: Names) -> z3.ExprRef:
    """Any value at all, to be used together with `facts`."""
    if t.kind in ("list", "dict", "set", "tuple", "record", "object"):
        d = sort(t).constructor(0)
        parts = [fresh(f"{name}.{i}", a, names) for i, a in enumerate(t.args)] if t.kind in ("tuple", "record", "object") else [z3.Const(names(f"{name}.{i}"), d.domain(i)) for i in range(d.arity())]
        return make(t, *parts)
    return z3.Const(names(name), sort(t))


def facts(t: Type, e: z3.ExprRef, names: Names) -> Iterator[z3.BoolRef]:
    """What is true of every value of this type."""
    match t.kind:
        case "list":
            yield size(t, e) >= 0
            if changeable(t.args[0]):
                i = z3.Int(names("i"))
                inner = list(facts(t.args[0], part(t, e, 0)[i], names))
                yield z3.ForAll([i], z3.And(*inner))
        case "set" | "dict":
            k, has, n = z3.Const(names("k"), sort(t.args[0])), part(t, e, 0), size(t, e)
            yield n >= 0
            yield z3.ForAll([k], z3.Implies(has[k], n > 0), patterns=[has[k]] if z3.is_const(has) else [])
            yield z3.Implies(n > 0, z3.Exists([k], has[k]))
            if t.kind == "dict" and changeable(t.args[1]):
                inner = list(facts(t.args[1], part(t, e, 1)[k], names))
                yield z3.ForAll([k], z3.And(*inner))
        case "optional":
            for f in facts(t.args[0], payload(t, e), names):
                yield z3.Implies(z3.Not(is_nothing(t, e)), f)
        case "tuple" | "record" | "object":
            for i, a in enumerate(t.args):
                yield from facts(a, part(t, e, i), names)


def equal(t: Type, a: z3.ExprRef, b: z3.ExprRef, names: Names) -> z3.BoolRef:
    """What `==` says in Python. Not for a float inside something else: there Python first asks if it is the same object."""
    match t.kind:
        case "float":
            return z3.fpEQ(a, b)
        case "list":
            i = z3.Int(names("i"))
            return z3.And(size(t, a) == size(t, b), z3.ForAll([i], z3.Implies(z3.And(0 <= i, i < size(t, a)), equal(t.args[0], part(t, a, 0)[i], part(t, b, 0)[i], names))))
        case "set":
            return z3.And(part(t, a, 0) == part(t, b, 0), size(t, a) == size(t, b))
        case "dict":
            k = z3.Const(names("k"), sort(t.args[0]))
            return z3.And(part(t, a, 0) == part(t, b, 0), size(t, a) == size(t, b), z3.ForAll([k], z3.Implies(part(t, a, 0)[k], equal(t.args[1], part(t, a, 1)[k], part(t, b, 1)[k], names))))
        case "optional":
            return z3.And(is_nothing(t, a) == is_nothing(t, b), z3.Or(is_nothing(t, a), equal(t.args[0], payload(t, a), payload(t, b), names)))
        case "tuple" | "record" | "object":
            return z3.And(*[equal(x, part(t, a, i), part(t, b, i), names) for i, x in enumerate(t.args)])
    return a == b


def text(s: str) -> z3.SeqRef:
    """A string for the solver, which reads \\u{...} in it as one character."""
    return z3.StringVal("".join(c if c.isascii() and c.isprintable() and c != "\\" else f"\\u{{{ord(c):x}}}" for c in s))


def untext(s: str) -> str:
    out, i = [], 0
    while i < len(s):
        end = s.find("}", i)
        if s.startswith("\\u{", i) and end > 0:
            out.append(chr(int(s[i + 3 : end], 16)))
            i = end + 1
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


class Unclear(Exception):
    """The solver left this value open."""


def show(model: z3.ModelRef, t: Type, e: z3.ExprRef) -> str:
    """A value from a counterexample, as it is written in Python, or `?` if the solver left it open."""
    try:
        return literal(model, t, e)
    except (Unclear, z3.Z3Exception, ValueError):
        return "?"


def literal(model: z3.ModelRef, t: Type, e: z3.ExprRef) -> str:
    if t.kind in ("int", "bool", "str", "float"):
        v = z3.simplify(model.eval(e, model_completion=True))
        if t == STR and z3.is_string_value(v):
            return repr(untext(v.as_string()))
        if t == FLOAT and z3.is_fp_value(v):
            if v.isNaN():
                return 'float("nan")'
            if v.isInf():
                return 'float("-inf")' if v.isNegative() else 'float("inf")'
            bits = model.eval(z3.fpToIEEEBV(v)).as_long()
            import struct

            return repr(struct.unpack(">d", bits.to_bytes(8, "big"))[0])
        if z3.is_int_value(v) or z3.is_true(v) or z3.is_false(v):
            return str(v)
        raise Unclear
    if t.kind == "var":
        # Any values will do as long as different ones stay different.
        found = re.search(r"!val!(\d+)$", str(model.eval(e, model_completion=True)))
        if not found:
            raise Unclear
        return repr(f"{t.name.lower()}{found[1]}")
    if t.kind == "call":
        return table(model, t, e)
    if t.kind == "optional":
        return "None" if z3.is_true(model.eval(is_nothing(t, e), model_completion=True)) else literal(model, t.args[0], payload(t, e))
    if t.kind in ("tuple", "record", "object"):
        parts = [literal(model, a, part(t, e, i)) for i, a in enumerate(t.args)]
        if t.kind != "tuple":
            inside = ", ".join(f"{f}={p}" for f, p in zip(t.fields, parts))
            # This is how it is, and not how to make it.
            return f"{t.name}({inside})" if t.alike else f"<{t.name} {inside}>"
        return f"({', '.join(parts)}{',' if len(parts) == 1 else ''})"
    n = int(literal(model, INT, size(t, e)))
    if t.kind == "list":
        return "[" + ", ".join([literal(model, t.args[0], part(t, e, 0)[i]) for i in range(min(n, 8))] + ([f"… {n} items"] if n > 8 else [])) + "]"
    has, keys = model.eval(part(t, e, 0), model_completion=True), []
    while z3.is_store(has):
        keys.append(has.arg(1))
        has = has.arg(0)
    if not z3.is_const_array(has) or z3.is_true(has.arg(0)):
        raise Unclear
    shown = {literal(model, t.args[0], k): k for k in keys if z3.is_true(model.eval(part(t, e, 0)[k], model_completion=True))}
    if len(shown) != n:
        raise Unclear
    if t.kind == "set":
        return "{" + ", ".join(shown) + "}" if shown else "set()"
    return "{" + ", ".join(f"{s}: {literal(model, t.args[1], part(t, e, 1)[k])}" for s, k in shown.items()) + "}"


def table(model: z3.ModelRef, t: Type, e: z3.ExprRef) -> str:
    """A function, written as a lambda that looks its answer up."""
    f, answers = model.eval(e, model_completion=True), {}
    while z3.is_store(f):
        *at, answer = f.children()[1:]
        keys = [literal(model, a, x) for a, x in zip(t.args, at)]
        answers.setdefault(keys[0] if len(keys) == 1 else f"({', '.join(keys)})", literal(model, t.args[-1], answer))
        f = f.arg(0)
    if not z3.is_const_array(f) or any("nan" in k for k in answers):
        raise Unclear
    names = [f"x{i}" for i in range(1, len(t.args))]
    other = literal(model, t.args[-1], f.arg(0))
    body = f"{{{', '.join(f'{k}: {v}' for k, v in answers.items())}}}.get({names[0] if len(names) == 1 else '(' + ', '.join(names) + ')'}, {other})" if answers else other
    return f"lambda {', '.join(names)}: {body}"
