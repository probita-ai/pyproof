"""Writes random functions on texts, floats, lists, dicts, sets and more, and compares proofs with real runs.

    python tests/fuzz_values.py --seed 1 --count 200

The input is fixed by `requires`, so what the function gives back and leaves behind is known exactly. Anything else
must never be proved, and neither may a function that fails.
"""

from __future__ import annotations

import argparse
import copy
import random
import sys
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any, TypeVar

import pyproven
from pyproven.verify import check

HEAD = """from collections.abc import Callable
from dataclasses import dataclass
from typing import TypeVar
from pyproven import decreases, ensures, invariant, modifies, old, raises, requires


T = TypeVar("T")
U = TypeVar("U")


@dataclass(frozen=True)
class P:
    n: int
    s: str = "z"


@dataclass
class Q:
    n: int
    xs: list[int]

    def add(self, k: int) -> int:
        modifies(self)
        ensures(lambda r: r == old(self.n) and self.n == r + k)
        self.n += k
        return self.n - k

    def note(self, k: int) -> None:
        modifies(self)
        ensures(lambda: len(self.xs) == len(old(self.xs)) + 1 and self.xs[-1] == k and all(self.xs[i] == old(self.xs)[i] for i in range(len(self.xs) - 1)))
        self.xs.append(k)

    def grab(self) -> int:
        modifies(self)
        raises(ValueError, self.n > 1)
        ensures(lambda r: r == self.n and r == old(self.n) + 5)
        self.n += 5
        if self.n > 6:
            raise ValueError
        return self.n

    def both(self, k: int) -> int:
        ensures(lambda r: r == self.n * 10 + k + len(self.xs))
        return self.n * 10 + k + len(self.xs)


def trade(a: Q, b: Q) -> None:
    modifies(a, b)
    ensures(lambda: a.n == old(b.n) and b.n == old(a.n))
    a.n, b.n = b.n, a.n


def first(xs: list[T], other: T) -> T:
    ensures(lambda r: r == (xs[0] if len(xs) > 0 else other))
    return xs[0] if xs else other


def twin(x: T, y: U) -> tuple[U, T]:
    ensures(lambda r: r == (y, x))
    return y, x


def put(xs: list[T], x: T) -> bool:
    modifies(xs)
    ensures(lambda r: r == (x in old(xs)) and len(xs) == len(old(xs)) + 1 and xs[-1] == x and all(xs[i] == old(xs)[i] for i in range(len(xs) - 1)))
    known = x in xs
    xs.append(x)
    return known


def each(f: Callable[[T], U], xs: list[T]) -> list[U]:
    ensures(lambda r: len(r) == len(xs) and all(r[i] == f(xs[i]) for i in range(len(xs))))
    return [f(x) for x in xs]


def ask(f: Callable[[int, T], U], n: int, x: T) -> U:
    ensures(lambda r: r == f(n, x))
    return f(n, x)


def twice(n: int) -> int:
    ensures(lambda r: r == 2 * n)
    return n + n


def push(xs: list[int], n: int) -> int:
    modifies(xs)
    ensures(lambda r: r == len(old(xs)) and len(xs) == r + 1 and xs[r] == n and all(xs[i] == old(xs)[i] for i in range(r)))
    xs.append(n)
    return len(xs) - 1


def copied(xs: list[int]) -> list[int]:
    ensures(lambda r: r == xs)
    return list(xs)


def itself(xs: list[int]) -> list[int]:
    ensures(lambda r: r == xs)
    return xs


def note(d: dict[str, int], k: str) -> None:
    requires(k not in d)
    modifies(d)
    ensures(lambda: k in d and d[k] == 7 and len(d) == len(old(d)) + 1 and all(j in d and d[j] == old(d)[j] for j in old(d)) and all(j == k or j in old(d) for j in d))
    d[k] = 7


def poke(g: list[list[int]], n: int) -> int:
    modifies(g)
    requires(len(g) > 0)
    ensures(lambda r: r == n and len(g) == len(old(g)) and len(g[0]) == len(old(g)[0]) + 1 and g[0][-1] == n)
    ensures(lambda r: all(g[0][i] == old(g)[0][i] for i in range(len(g[0]) - 1)) and all(i == 0 or g[i] == old(g)[i] for i in range(len(g))))
    g[0].append(n)
    return n


def both(xs: list[int], n: int) -> int:
    ensures(lambda r: r == len(xs) * 10 + n)
    return len(xs) * 10 + n


def sum_of(xs: list[int]) -> int:
    ensures(lambda r: r == len(xs))
    return len(xs)


def small(n: int) -> int:
    raises(ValueError, n > 5)
    ensures(lambda r: r == n)
    if n > 5:
        raise ValueError("big")
    return n


def half(xs: list[int], n: int) -> int:
    modifies(xs)
    raises(KeyError, n == 1)
    raises(ValueError, n > 1)
    ensures(lambda r: r == n and len(xs) == len(old(xs)) + 2 and xs[-1] == n)
    xs.append(3)
    if n == 1:
        raise KeyError
    if n > 1:
        raise ValueError(n)
    xs.append(n)
    return n


"""
PARAMS = {"n": "int", "s": "str", "x": "float", "c": "bool", "xs": "list[int]", "ys": "list[int]", "ws": "list[str]", "d": "dict[str, int]", "z": "set[int]", "o": "int | None", "p": "P", "t": "tuple[int, str]", "g": "list[list[int]]", "m": "dict[str, list[int]]", "a": "Q", "b": "Q", "h": "list[Q]"}
CHANGED = ("xs", "ws", "d", "z", "g", "m", "a", "b", "h")


# Not an Exception, so that no function handles it.
class Skip(BaseException):
    pass


class Broken(BaseException):
    pass


class Writer:
    def __init__(self, rng: random.Random) -> None:
        self.r, self.n = rng, 0
        self.names: dict[str, str] = dict(PARAMS)

    def of(self, t: str) -> list[str]:
        return [n for n, u in self.names.items() if u == t]

    def make(self, t: str, depth: int = 2) -> str:
        r, known = self.r, self.of(t)
        if known and (depth <= 0 or r.random() < 0.35):
            return r.choice(known)
        go = lambda u: self.make(u, depth - 1)  # noqa: E731
        xs = r.choice([*self.of("list[int]")])
        ws = r.choice(self.of("list[str]"))
        d, z = r.choice(self.of("dict[str, int]")), r.choice(self.of("set[int]"))
        if r.random() < 0.12 and depth > 0 and "lambda" not in (f := self.generic(t, depth)) * (depth < 2):
            return f
        few = lambda u: ", ".join(go(u) for _ in range(r.randint(1, 2)))  # noqa: E731
        match t:
            case "int":
                return r.choice([
                    lambda: str(r.randint(-3, 3)), lambda: f"({go('int')} {r.choice('+-*')} {go('int')})", lambda: f"len({r.choice([go('str'), xs, ws, d, z])})",
                    lambda: f"{xs}[{r.choice([go('int'), '0', '-1'])}]", lambda: f"{d}[{go('str')}]", lambda: f"{d}.get({go('str')}, {go('int')})", lambda: f"{go('str')}.find({go('str')})",
                    lambda: "p.n", lambda: "t[0]", lambda: f"({go('int')} if {go('bool')} else {go('int')})", lambda: "(o if o is not None else 9)", lambda: "o",
                    lambda: "xs.pop()", lambda: f"push(xs, {go('int')})", lambda: f"small({go('int')})", lambda: f"{d}.pop({go('str')})",
                    lambda: f"({go('int')} {r.choice(['//', '%'])} {go('int')})", lambda: f"max({go('int')}, {go('int')})",
                ])()
            case "str":
                return r.choice([
                    lambda: repr(r.choice(["", "a", "b", "ab", "ba", "é\\"])), lambda: f"({go('str')} + {go('str')})", lambda: f"{go('str')}[{r.choice([go('int'), '0', '-1'])}]",
                    lambda: f"{go('str')}[{go('int')}:{r.choice(['', go('int')])}]", lambda: f"f'{{n}}{{{r.choice(['s', 'c', 'p.s'])}}}'", lambda: f"str({go('int')})", lambda: f"{ws}[{r.choice(['0', '-1', go('int')])}]",
                    lambda: "p.s", lambda: "t[1]", lambda: f"{go('str')}.{r.choice(['removeprefix', 'removesuffix'])}({go('str')})",
                ])()
            case "float":
                return r.choice([lambda: r.choice(["0.1", "0.0", "-2.5", "1e300", "3.0"]), lambda: f"({go('float')} {r.choice('+-*/')} {go('float')})", lambda: f"({go('float')} {r.choice('+-*/')} 2)", lambda: f"abs({go('float')})", lambda: f"min({go('float')}, {go('float')})", lambda: f"-{go('float')}"])()
            case "bool":
                return r.choice([
                    lambda: f"{go('int')} {r.choice(['<', '<=', '==', '!='])} {go('int')}", lambda: f"{go('float')} {r.choice(['<', '>=', '==', '!='])} {go('float')}", lambda: f"{go('str')} {r.choice(['==', 'in', 'not in'])} {go('str')}",
                    lambda: f"{go('int')} in {r.choice([xs, z])}", lambda: f"{go('str')} in {r.choice([ws, d])}", lambda: f"{go('list[int]')} == {go('list[int]')}", lambda: f"{go('str')}.{r.choice(['startswith', 'endswith'])}({go('str')})",
                    lambda: f"o is {r.choice(['', 'not '])}None", lambda: f"({go('bool')} {r.choice(['and', 'or'])} {go('bool')})", lambda: f"(not {go('bool')})", lambda: f"p == {go('P')}", lambda: f"t == {go('tuple[int, str]')}",
                    lambda: f"{r.choice(['all', 'any'])}(v {r.choice(['<', '>', '=='])} {go('int')} for v in {r.choice([xs, z])})", lambda: f"any(q in {d} and {d}[q] > 1 for q in {ws})",
                    lambda: f"{r.choice(self.of('set[int]'))} == {go('set[int]')}", lambda: f"{r.choice(self.of('dict[str, int]'))} == {go('dict[str, int]')}",
                ])()
            case "list[int]":
                return r.choice([lambda: f"[{few('int')}]", lambda: f"({go(t)} + {go(t)})", lambda: f"{go(t)}[{go('int')}:{r.choice(['', go('int')])}]", lambda: f"list({go(t)})", lambda: f"{xs}.copy()", lambda: f"[v {r.choice('+-*')} {self.r.choice(['n', '2', 'len(s)'])} for v in {go(t)}]", lambda: f"copied({go(t)})", lambda: f"list({z})", lambda: f"[v + 1 for v in {d}.values()]", lambda: f"itself({go(t)})", lambda: f"[i * 2 for i in range({r.choice(['3', 'len(s)', 'n'])})]"])()
            case "list[str]":
                return r.choice([lambda: f"[{few('str')}]", lambda: f"{go(t)}[{go('int')}:]", lambda: f"[v + s for v in {go(t)}]", lambda: f"list({d})", lambda: f"list({go(t)})"])()
            case "dict[str, int]":
                return r.choice([lambda: f"{{{go('str')}: {go('int')}, {go('str')}: {go('int')}}}", lambda: f"dict({d})", lambda: f"{d}.copy()"])()
            case "set[int]":
                return r.choice([lambda: f"{{{few('int')}}}", lambda: f"set({z})"])()
            case "int | None":
                return r.choice([lambda: "None", lambda: go("int"), lambda: f"{d}.get({go('str')})"])()
            case "P":
                return r.choice([lambda: f"P({go('int')}, {go('str')})", lambda: f"P(n={go('int')})"])()
        return f"({go('int')}, {go('str')})"

    def generic(self, t: str, depth: int) -> str:
        r, go = self.r, lambda u: self.make(u, depth - 1)
        if t.startswith("list["):
            of = r.choice(["int", "str"])
            return f"each({'twice' if (of, t) == ('int', 'list[int]') and r.random() < 0.3 else self.function([of], t[5:-1])}, {go(f'list[{of}]')})"
        if t in ("int", "str") and r.random() < 0.5:
            return f"first({go(f'list[{t}]')}, {go(t)})"
        if r.random() < 0.3 and t != "int | None":
            return f"twin({go('int')}, {go(t)})[0]"
        of = r.choice(["int", "str", "P", "bool"])
        if t == "bool" and r.random() < 0.3:
            return r.choice([f"put(xs, {go('int')})", f"put(ws, {go('str')})"])
        return f"ask({self.function(['int', of], t)}, {go('int')}, {go(of)})" if t in ("int", "str", "bool", "float", "P") else go(t)

    def function(self, takes: list[str], gives: str) -> str:
        """A lambda. Its variables can have the names of others."""
        self.n += 1
        names = [self.r.choice([f"a{self.n}", f"a{self.n}", "n"]), f"b{self.n}"][: len(takes)]
        before = dict(self.names)
        self.names |= dict(zip(names, takes))
        body = self.make(gives, 1)
        self.names = before
        return f"lambda {', '.join(names)}: {body}"

    def inner(self) -> str:
        """Changes a list inside another one."""
        r, one = self.r, self.make("int", 1)
        if r.random() < 0.6:
            q, o = r.choice(["a", "a", "b", "h[0]", "h[-1]", "q"]), r.choice(["a", "b", "h[0]"])
            return r.choice([
                f"{q}.n = {one}", f"{q}.n += {one}", f"{q}.xs = {self.make('list[int]', 1)}", f"{q}.xs.append({one})", f"{q}.xs[0] = {one}", f"n = {q}.xs.pop()", f"{q}.xs += {self.make('list[int]', 1)}", f"n = {q}.add({one})", f"{q}.note({one})", f"n = {q}.grab()",
                f"n = {q}.both({q}.add(1))", f"n = {q}.n + {o}.add({one})", f"n = {o}.both({one})", f"trade({q}, {o})", "trade(a, b)", f"h.append({r.choice([q, f'Q({one}, [1])', 'Q(1, xs)', 'Q(1, list(xs))'])})", f"n = h.pop().{r.choice(['n', 'add(1)', 'both(2)'])}", f"q = {r.choice(['a', 'b', 'h[0]', 'Q(n, [2])'])}", f"xs = {r.choice(['', 'list'])}({q}.xs)",
                f"{q}.n, {o}.n = {o}.n, {q}.n", f"c = {q} == {o}", f"n = len({q}.xs) + {q}.xs.pop()", f"{q} = {o}", f"h[0] = Q({o}.n, list({o}.xs))", f"n = both({q}.xs, {q}.xs.pop())", f"push({q}.xs, {one})",
            ])
        row = r.choice(["g[0]", "g[-1]", "g[1]", f"g[{self.make('int', 0)}]", "m['a']", "m['b']", f"m[{self.make('str', 0)}]"])
        return r.choice([
            f"{row}.append({one})", f"{row}[{r.choice(['0', '-1', one])}] = {one}", f"{row}[0] += {one}", f"{row} += {self.make('list[int]', 1)}", f"n = {row}.pop()", f"n = len({row}) + {row}.pop()",
            f"{row}.extend({r.choice(['g[0]', 'xs'])})", f"{row}.clear()", f"{r.choice(['g[0]', 'm[s]'])} = {self.make('list[int]', 1)}", f"g.append({r.choice(['[1]', 'list(xs)', 'xs', 'g[0]'])})", "g.pop()", "del m['a']",
            f"n = push(g[0], {one})", f"n = poke(g, {one})", f"n = len(g[0]) + poke(g, {one})", f"n = both(g[0], {row}.pop())", f"n = g[0][0] + sum_of({row})", f"xs = {row}", f"xs = list({row})",
        ])

    def attempt(self, pad: str, depth: int, loop: bool) -> list[str]:
        r = self.r
        inner = pad + "    "
        out = [f"{pad}try:", *self.block(inner, depth - 1, loop)]
        if r.random() < 0.5:
            out.append(inner + r.choice([f"{r.choice(['n', 'v0'])} = half(xs, {self.make('int', 1)})", f"n = d[{self.make('str', 0)}]", f"n = {self.make('int', 0)} // {self.make('int', 1)}", f"n = xs[{self.make('int', 1)}]", f"if {self.make('bool', 1)}:\n{inner}    raise {r.choice(['ValueError', 'KeyError(n)', 'IndexError'])}"]))
        if r.random() < 0.3:
            out += self.block(inner, 0, loop)
        for _ in range(r.choice([1, 1, 2])):
            kind = r.choice(["KeyError", "IndexError", "ValueError", "LookupError", "(ValueError, KeyError)", "ZeroDivisionError", "Exception", "Exception"])
            name = r.random() < 0.4
            out += [f"{pad}except {kind}{' as e' if name else ''}:", *self.block(inner, depth - 1, loop)]
            if r.random() < 0.15:
                out.append(inner + r.choice(["raise", f"raise ValueError({'e' if name else 'n'})"]))
        if r.random() < 0.3:
            out += [f"{pad}else:", *self.block(inner, depth - 1, loop)]
        if r.random() < 0.35:
            # What may leave the body is seen here first.
            out += [f"{pad}finally:", *[x for x in self.block(inner, 0) if "return" not in x], inner + r.choice(["n += 1", "xs.append(7)", "xs.clear()", "v0 = 8" if "v0" in self.names else "n = 0"])]
        return out

    def block(self, pad: str, depth: int, loop: bool = False) -> list[str]:
        out: list[str] = []
        r = self.r
        for _ in range(r.randint(2, 4) if depth == 2 else r.randint(1, 2)):
            xs, ws, d, z = (r.choice(self.of(t)) for t in ("list[int]", "list[str]", "dict[str, int]", "set[int]"))
            # Writing to a parameter that was not listed is refused, so mostly do not.
            own = [n for n in self.of("list[int]") if n != "ys"]
            xs = r.choice(own) if r.random() < 0.95 else xs
            k = r.randrange(24)
            if k > 18:
                out.append(pad + self.inner())
                continue
            if k < 5:
                t = r.choice([*PARAMS.values(), "list[int]", "list[int]"])
                self.n += 1
                known = self.of(t)
                name = r.choice(known) if r.random() < 0.3 else f"v{self.n}"
                value = r.choice(known) if t in ("list[int]", "dict[str, int]") and r.random() < 0.3 else self.make(t) if t not in ("list[list[int]]", "dict[str, list[int]]", "Q", "list[Q]") else r.choice(known)
                new = name not in self.names
                out.append(f"{pad}{name}{f': {t}' if new else ''} = {value}")
                if depth == 2:
                    self.names[name] = t
            elif k == 5:
                out.append(f"{pad}{xs}[{self.make('int', 1)}] {r.choice(['=', '+=', '='])} {self.make('int', 1)}")
            elif k == 6:
                out.append(pad + r.choice([f"{xs}.append({self.make('int', 1)})", f"{xs}.extend({self.make('list[int]', 1)})", f"{xs} += {self.make('list[int]', 1)}", f"{xs}.clear()", f"{xs}.pop()", f"push({xs}, {self.make('int', 1)})"]))
            elif k == 7:
                out.append(pad + r.choice([f"{d}[{self.make('str', 1)}] = {self.make('int', 1)}", f"del {d}[{self.make('str', 1)}]", f"note({d}, {self.make('str', 1)})", f"{d}.pop({self.make('str', 1)})", f"{d}[{self.make('str', 0)}] += 1"]))
            elif k == 8:
                out.append(f"{pad}{z}.{r.choice(['add', 'add', 'discard', 'remove'])}({self.make('int', 1)})")
            elif k == 9:
                out.append(f"{pad}{ws}.append({self.make('str', 1)})")
            elif k == 10:
                out.append(f"{pad}{xs}[{r.choice(['0', 'n'])}], {xs}[-1] = {xs}[-1], {xs}[{r.choice(['0', 'n'])}]")
            elif k in (11, 12) and depth:
                out += [f"{pad}if {self.make('bool')}:", *self.block(pad + "    ", depth - 1, loop)]
                if r.random() < 0.5:
                    out += [f"{pad}else:", *self.block(pad + "    ", depth - 1, loop)]
            elif k == 13 and loop:
                out.append(f"{pad}if {self.make('bool', 1)}:\n{pad}    {r.choice(['break', 'continue'])}")
            elif k >= 17 and depth:
                out += self.attempt(pad, depth, loop)
            elif k >= 14 and depth == 2:
                self.n += 1
                i, v = f"i{self.n}", f"w{self.n}"
                kind = r.randrange(9)
                nested = r.choice(["a.xs", "b.xs", "h[0].xs", "g[0]", "g[0:][0]", "list(g)[0]", "m['a']", "h[0:][0].xs", "[5, 6]"])
                head = [f"for {i} in range(2):", f"for {v} in {xs}:", f"for {i}, {v} in enumerate({xs}):", f"for {v} in {d}:", f"for {v}, {i} in {d}.items():", f"for {v} in {r.choice([z, d + '.values()'])}:", f"for {v} in {nested}:", f"for {i}, {v} in enumerate({nested}):", "for q in h:"][kind]
                before = dict(self.names)
                self.names |= {i: "int"} if kind in (0, 2, 7) else {}
                facts = [self.make("bool", 1), f"len({xs}) == len({r.choice(self.of('list[int]'))})", f"{xs} == old({r.choice(['xs', 'ys'])})", f"len({xs}) == {i if kind in (0, 2) else 'n'}", "a.n == old(a.n)", "len(b.xs) == len(old(b.xs))"]
                out += [f"{pad}{head}", *[f"{pad}    invariant({f})" for f in r.sample(facts, r.randint(0, 2)) if ".pop" not in f and "push" not in f and "put" not in f]]
                self.names |= {} if not kind else {v: "str"} if kind == 3 else {v: "str", i: "int"} if kind == 4 else {} if kind == 8 else {v: "int"}
                out += self.block(pad + "    ", 1, True)
                self.names = before
        return out or [f"{pad}pass"]


def value(rng: random.Random, t: str) -> Any:
    number, word = (lambda: rng.randint(-2, 3)), (lambda: rng.choice(["", "a", "b", "ab", "aba"]))
    some = range(rng.randint(0, 3))
    return {
        "int": number, "str": word, "float": lambda: rng.choice([0.0, -0.0, 0.5, 1.1, -3.0, 1e308]), "bool": lambda: rng.random() < 0.5, "list[int]": lambda: [number() for _ in some], "list[str]": lambda: [word() for _ in some],
        "list[list[int]]": lambda: [[number() for _ in range(rng.randint(0, 2))] for _ in range(rng.randint(0, 3))], "dict[str, list[int]]": lambda: {k: [number() for _ in range(rng.randint(0, 2))] for k in ("a", "b") if rng.random() < 0.7},
        "Q": lambda: Q(number(), [number() for _ in some]), "list[Q]": lambda: [Q(number(), [number() for _ in range(rng.randint(0, 2))]) for _ in range(rng.randint(0, 2))],
        "dict[str, int]": lambda: {word(): number() for _ in some}, "set[int]": lambda: {number() for _ in some}, "int | None": lambda: rng.choice([None, number()]), "P": lambda: P(number(), word()), "tuple[int, str]": lambda: (number(), word()),
    }[t]()


@dataclass(frozen=True)
class P:
    n: int
    s: str = "z"


@dataclass
class Q:
    n: int
    xs: list[int]


def same(name: str, v: Any) -> str:
    """The value as a condition."""
    if v is None:
        return f"{name} is None"
    if isinstance(v, float):
        return f"{name} != {name}" if v != v else f"{name} == {v!r}" if abs(v) != float("inf") else f"{name} {'>' if v > 0 else '<'} {'' if v > 0 else '-'}1.7976931348623157e308"
    if v in ([], {}, set()) and isinstance(v, (list, dict, set)):
        return f"len({name}) == 0"
    return f"{name} == {v!r}"


def other(v: Any) -> Any:
    """A value close to this one, but not it."""
    if v is None:
        return 1
    if isinstance(v, bool):
        return not v
    if isinstance(v, (int, float)):
        return v + 1 if v + 1 != v and v == v else 0.0
    if isinstance(v, str):
        return v + "a"
    if isinstance(v, list):
        return v[:-1] if v else [1]
    if isinstance(v, dict):
        return {**v, "zz": 1}
    if isinstance(v, set):
        return v | {77}
    if isinstance(v, Q):
        return Q(v.n, v.xs + [1]) if v.n % 2 else Q(v.n + 1, v.xs)
    return P(v.n + 1, v.s) if isinstance(v, P) else (v[0] + 1, v[1])


def large(v: Any) -> bool:
    """Whether this is, or holds, a list that keeps growing."""
    if isinstance(v, (list, dict, set, str)) and len(v) > 200:
        return True
    return any(map(large, v)) if isinstance(v, (list, tuple)) else any(map(large, vars(v).values())) if hasattr(v, "xs") and hasattr(v, "__dict__") else False


def run(source: str, inputs: dict[str, Any]) -> tuple[Any, dict[str, Any]]:
    """What really happens. Broken contracts are noticed."""
    rounds = 0

    def invariant(ok: bool) -> None:
        nonlocal rounds
        rounds += 1
        if rounds > 200:
            raise Skip
        if not ok:
            raise Broken

    def needed(ok: bool) -> None:
        if not ok:
            raise Broken

    env: dict[str, Any] = {n: getattr(pyproven, n) for n in pyproven.__all__} | {"dataclass": dataclass, "TypeVar": TypeVar, "Callable": Callable, "__name__": __name__, "requires": needed, "invariant": invariant}
    # old(...) in an invariant is the only one that is looked at while running.
    first = {f"was_{n}": copy.deepcopy(v) for n, v in inputs.items()}
    lines = [x for x in source.splitlines() if not x.startswith("from ")]
    lines = [x.replace("old(xs)", "was_xs").replace("old(ys)", "was_ys").replace("old(a.n)", "was_a.n").replace("old(b.xs)", "was_b.xs") if x.strip().startswith("invariant") else x for x in lines]
    env |= first
    exec("\n".join(lines), env)

    def there(v: Any) -> Any:
        if isinstance(v, list):
            return [there(x) for x in v]
        return env["P"](v.n, v.s) if isinstance(v, P) else env["Q"](v.n, list(v.xs)) if isinstance(v, Q) else copy.deepcopy(v)

    given = {n: there(v) for n, v in inputs.items()}
    steps = 0

    def trace(frame: Any, *_: Any) -> Any:
        # A loop that adds to its own list never ends, and one that doubles it fills the memory.
        nonlocal steps
        steps += 1
        if steps > 5000 or any(map(large, frame.f_locals.values())):
            raise Skip
        return trace

    sys.settrace(trace)
    try:
        result = env["f"](**given)
    finally:
        sys.settrace(None)

    def plain(v: Any) -> Any:
        if isinstance(v, list):
            return [plain(x) for x in v]
        return P(v.n, v.s) if type(v).__name__ == "P" else Q(v.n, v.xs) if type(v).__name__ == "Q" else v

    return tuple(plain(v) for v in result), {n: plain(v) for n, v in given.items()}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=random.randrange(10**6))
    parser.add_argument("--count", type=int, default=100)
    args = parser.parse_args(argv)
    rng = random.Random(args.seed)
    tally: dict[str, int] = {}
    problems = 0

    def problem(what: str, source: str, detail: object) -> None:
        nonlocal problems
        problems += 1
        print(f"\n{what}: {detail}\n{source[len(HEAD):]}")

    for _ in range(args.count):
        w = Writer(rng)
        body = w.block("    ", 2)
        results = [(rng.choice(ns), t) for t in dict.fromkeys(PARAMS.values()) if (ns := w.of(t)) and rng.random() < 0.6]
        while len(results) < 2:
            results.append((rng.choice(w.of("int")), "int"))
        inputs = {n: value(rng, t) for n, t in PARAMS.items()}
        changed = [n for n in CHANGED if rng.random() < 0.97]
        head = f"def f({', '.join(f'{n}: {t}' for n, t in PARAMS.items())}) -> tuple[{', '.join(t for _, t in results)}]:\n"
        head += "".join(f"    requires({same(n, v)})\n" for n, v in inputs.items())
        text = "\n".join(line for line in body)
        end = f"\n    return {', '.join(n if rng.random() < 0.5 or t in ('dict[str, int]', 'set[int]', 'list[list[int]]', 'dict[str, list[int]]', 'Q', 'list[Q]') else w.make(t, 1) for n, t in results)}\n"
        modifies = f"    modifies({', '.join(changed)})\n" if changed else ""
        source = HEAD + head + modifies + "PROMISE\n" + text + end
        failed: Exception | None = None
        out, after = (), inputs
        try:
            out, after = run(source.replace("PROMISE", ""), inputs)
        except Skip:
            continue
        except (IndexError, KeyError, ValueError, TypeError, ZeroDivisionError, NameError, RuntimeError, AttributeError, Broken) as e:
            failed = e
        true = [same(f"r[{i}]", v) for i, v in enumerate(out)] + [same(n, after[n]) for n in changed]
        claims = [(" and ".join(true) or "r[0] == r[0] + 0", failed is None)]
        if failed is None:
            i = rng.randrange(len(out) + len(changed))
            name, v = (f"r[{i}]", out[i]) if i < len(out) else (changed[i - len(out)], after[changed[i - len(out)]])
            claims.append((same(name, other(v)), False))
            # Whatever is taken for granted wrongly rules out what really happens.
            claims.append((f"not ({' and '.join(true)})" if true else "r != r", False))
        for claim, right in claims:
            full = source.replace("PROMISE", f"    ensures(lambda r: {claim})")
            try:
                r = next(r for r in check(full, 1500, {"f"}) if r.name == "f")
            except Exception as e:  # noqa: BLE001
                problem("CRASH", full, repr(e))
                continue
            kind = f"{'right' if right else 'wrong'}: {r.status}"
            tally[kind] = tally.get(kind, 0) + 1
            if r.status in ("verified", "conditional") and not right:
                problem("FALSE PROOF", full, repr(failed) if failed else (out, after))
            # A run does not look at an invariant when a loop goes round zero times, or at types.
            if right and any(f.reason == "false" and not f.abstract and "invariant(" not in full.splitlines()[f.line - 1] and f.kind != "none" for f in r.failures):
                problem("WRONG COUNTEREXAMPLE", full, r.failures)
            if r.status == "unsupported":
                why = "refused: " + (r.message or "").split(":")[0][:60]
                tally[why] = tally.get(why, 0) + 1
    print(f"seed {args.seed}: {problems} problem(s).")
    for k, v in sorted(tally.items(), key=lambda x: -x[1]):
        print(f"  {v:5} {k}")
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
