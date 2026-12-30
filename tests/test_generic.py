"""Generic functions, and functions as arguments."""

import sys

import pytest

from pyproven.runtime import holds
from pyproven.verify import check

START = '''
from collections.abc import Callable
from dataclasses import dataclass
from typing import TypeVar
from pyproven import requires, ensures, invariant, decreases, modifies, raises, old

T = TypeVar("T")
A = TypeVar("A")
B = TypeVar("B")


@dataclass(frozen=True)
class Item:
    name: str
    price: int


def first(xs: list[T], other: T) -> T:
    ensures(lambda r: r == (xs[0] if len(xs) > 0 else other))
    return xs[0] if xs else other


def put(xs: list[T], x: T) -> None:
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)) + 1)
    xs.append(x)


def unique(xs: list[T]) -> list[T]:
    ensures(lambda r: all(x in xs for x in r))
    ensures(lambda r: all(x in r for x in xs))
    out: list[T] = []
    for i in range(len(xs)):
        invariant(all(x in xs for x in out))
        invariant(all(xs[j] in out for j in range(i)))
        if xs[i] not in out:
            out.append(xs[i])
    return out


def counts(xs: list[T]) -> dict[T, int]:
    ensures(lambda r: all(x in r for x in xs))
    ensures(lambda r: all(r[k] >= 1 for k in r))
    out: dict[T, int] = {}
    for i in range(len(xs)):
        invariant(all(xs[j] in out for j in range(i)))
        invariant(all(out[k] >= 1 for k in out))
        x = xs[i]
        out[x] = out[x] + 1 if x in out else 1
    return out


def copies(x: T, n: int) -> list[T]:
    requires(n >= 0)
    ensures(lambda r: len(r) == n)
    return [x for _ in range(n)]


def apply_all(f: Callable[[A], B], xs: list[A]) -> list[B]:
    ensures(lambda r: len(r) == len(xs))
    ensures(lambda r: all(r[i] == f(xs[i]) for i in range(len(xs))))
    return [f(x) for x in xs]


def keep(f: Callable[[T], bool], xs: list[T]) -> list[T]:
    ensures(lambda r: all(f(x) for x in r))
    out: list[T] = []
    for x in xs:
        invariant(all(f(y) for y in out))
        if f(x):
            out.append(x)
    return out


def fold(f: Callable[[B, A], B], start: B, xs: list[A]) -> B:
    out = start
    ensures_nothing = 0
    for x in xs:
        out = f(out, x)
    return out


def twice(n: int) -> int:
    ensures(lambda r: r == 2 * n)
    return n + n


def half(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r >= 0)
    return n // 2


def forever(n: int) -> int:
    ensures(lambda r: r == n and r == n + 1)
    while True:
        invariant(True)
    return n
'''.replace("    ensures_nothing = 0\n", "").replace("    out = start\n", "    ensures(lambda r: len(xs) > 0 or r == start)\n    out = start\n").replace("    for x in xs:\n        out = f(", "    for x in xs:\n        invariant(len(xs) > 0 or out == start)\n        out = f(")


def verdict(body: str, name: str) -> tuple[str, str]:
    r = next(r for r in check(START + body, 5000) if r.name == name)
    return r.status, r.message or "; ".join(f"{f.kind} {f.text}" for f in r.failures)


def test_the_functions_themselves() -> None:
    got = {r.name: (r.status, r.message or r.failures) for r in check(START, 5000)}
    assert {n for n, (s, _) in got.items() if s != "verified"} == set(), got


GOOD = {
    "ints": '''
def ints(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda r: r == xs[0])
    return first(xs, 0)
''',
    "texts": '''
def texts(xs: list[str]) -> str:
    ensures(lambda r: len(xs) > 0 or r == "none")
    return first(xs, "none")
''',
    "items": '''
def items(xs: list[Item]) -> Item:
    ensures(lambda r: len(xs) > 0 or r.price == 3)
    return first(xs, Item("a", 3))
''',
    "pairs": '''
def pairs(xs: list[tuple[int, str]]) -> int:
    ensures(lambda r: r >= 0)
    return len(unique(xs))
''',
    "floats": '''
def floats() -> list[float]:
    ensures(lambda r: len(r) == 3)
    return copies(1.5, 3)
''',
    "changed": '''
def changed(xs: list[int]) -> None:
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)) + 2)
    put(xs, 1)
    put(xs, 2)
''',
    "own": '''
def own(xs: list[A], y: A) -> A:
    ensures(lambda r: len(xs) > 0 or r == y)
    return first(xs, y)
''',
    "keys": '''
def keys(xs: list[str]) -> bool:
    requires("a" in xs)
    ensures(lambda r: r)
    d = counts(xs)
    return "a" in d and d["a"] >= 1
''',
    "added": '''
def added(xs: list[int], n: int) -> list[int]:
    ensures(lambda r: all(r[i] == xs[i] + n for i in range(len(xs))))
    return apply_all(lambda x: x + n, xs)
''',
    "names": '''
def names(xs: list[Item]) -> list[str]:
    ensures(lambda r: all(r[i] == xs[i].name for i in range(len(xs))))
    return apply_all(lambda x: x.name, xs)
''',
    "doubled": '''
def doubled(xs: list[int]) -> list[int]:
    ensures(lambda r: all(r[i] == 2 * xs[i] for i in range(len(xs))))
    return apply_all(twice, xs)
''',
    "lengths": '''
def lengths(xs: list[str]) -> list[int]:
    ensures(lambda r: all(r[i] == len(xs[i]) for i in range(len(xs))))
    return apply_all(len, xs)
''',
    "allowed": '''
def allowed(xs: list[int], ok: list[int]) -> list[int]:
    ensures(lambda r: all(x in ok for x in r))
    return keep(lambda x: x in ok, xs)
''',
    "largest": '''
def largest(xs: list[int]) -> int:
    ensures(lambda r: len(xs) > 0 or r == 0)
    return fold(max, 0, xs)
''',
    "on": '''
def on(f: Callable[[int], int], xs: list[int]) -> list[int]:
    ensures(lambda r: all(r[i] == f(xs[i]) for i in range(len(xs))))
    return apply_all(f, xs)
''',
    "needs": '''
def bounded(f: Callable[[int], int], n: int) -> int:
    requires(all(f(i) >= 0 for i in range(n)))
    requires(n > 0)
    ensures(lambda r: r >= 0)
    return f(0)

def needs(n: int) -> int:
    ensures(lambda r: r >= 0)
    return bounded(lambda i: i * i + 1, 5)
''',
}


@pytest.mark.parametrize("name", GOOD)
def test_good(name: str) -> None:
    assert verdict(GOOD[name], name)[0] == "verified", verdict(GOOD[name], name)


# What must not be proved, and what the answer has to mention.
BAD = {
    "nan": ("def nan(xs: list[float]) -> float:\n    ensures(lambda r: len(xs) == 0 or r == xs[0])\n    return first(xs, 0.0)\n", "nan is not equal"),
    "nan2": ("def through(xs: list[T], y: T) -> T:\n    ensures(lambda r: len(xs) >= 0 and len(r_(xs)) >= 0)\n    return first(xs, y)\n".replace(" and len(r_(xs)) >= 0", "") + "def nan2(xs: list[float]) -> float:\n    ensures(lambda r: r > 0.0)\n    return through(xs, 0.0)\n", "nan is not equal"),
    "rows": ("def rows(xs: list[list[int]], ys: list[int]) -> int:\n    ensures(lambda r: r >= 0)\n    return len(first(xs, ys))\n", "cannot change"),
    "twins": ("def twins(x: list[int]) -> int:\n    ensures(lambda r: r == 2)\n    return len(copies(x, 2))\n", "cannot change"),
    "maybe": ("def maybe(xs: list[int | None]) -> int:\n    ensures(lambda r: r >= 0)\n    return len(unique(xs))\n", "not None"),
    "pair_keys": ("def pair_keys(xs: list[tuple[int, int]]) -> int:\n    ensures(lambda r: r >= 0)\n    return len(counts(xs))\n", "not supported"),
    "truth": ("def truth(x: T) -> bool:\n    ensures(lambda r: r)\n    return True if x else False\n", "counts as true"),
    "written": ("def written(x: T) -> str:\n    ensures(lambda r: len(r) >= 0)\n    return str(x)\n", "writing out"),
    "less": ("def less(x: T, y: T) -> bool:\n    ensures(lambda r: r == (x < y))\n    return x < y\n", "not supported on T"),
    "same": ("def same(x: T, y: T) -> bool:\n    ensures(lambda r: r)\n    return x == y\n", "ensures"),
    "number": ("def number(x: T) -> T:\n    ensures(lambda r: r == 1)\n    return x\n", "expected"),
    "divides": ("def divides(xs: list[int]) -> list[int]:\n    ensures(lambda r: len(r) == len(xs))\n    return apply_all(lambda x: 10 // x, xs)\n", "division"),
    "hidden": ("def hidden(xs: list[int]) -> int:\n    ensures(lambda r: r == len(xs))\n    try:\n        return len(apply_all(lambda x: 10 // x, xs))\n    except ZeroDivisionError:\n        return len(xs)\n", "division"),
    "partly": ("def partly(xs: list[int]) -> list[int]:\n    ensures(lambda r: len(r) == len(xs))\n    return apply_all(half, xs)\n", "requires"),
    "false": ("def false(xs: list[int]) -> int:\n    ensures(lambda r: r == 7)\n    keep_it = apply_all(forever, [1])\n    return 5\n", "always end"),
    "itself": ("def itself(n: int) -> int:\n    decreases(n)\n    ensures(lambda r: r == 1)\n    return first(apply_all(itself, [n]), 1)\n", "always end"),
    "moving": ("def push(f: Callable[[int], bool], xs: list[int]) -> bool:\n    modifies(xs)\n    ensures(lambda r: r == f(1))\n    a = f(1)\n    xs.append(1)\n    return a\n\ndef moving(xs: list[int]) -> bool:\n    modifies(xs)\n    ensures(lambda r: r)\n    return push(lambda x: x in xs, xs)\n", "can change"),
    "kept": ("def kept(f: Callable[[int], int]) -> list[int]:\n    ensures(lambda r: len(r) == 1)\n    g = f\n    return [1]\n", "only be called"),
    "wrong": ("def wrong(f: Callable[[int], int]) -> int:\n    ensures(lambda r: r > 0)\n    return f(3)\n", "ensures"),
    "unclear": ("def nothing(n: int) -> list[T]:\n    ensures(lambda r: len(r) == 0)\n    out: list[T] = []\n    return out\n\ndef unclear() -> int:\n    ensures(lambda r: r == 0)\n    return len(nothing(1))\n", "not clear"),
}


@pytest.mark.parametrize("name", BAD)
def test_bad(name: str) -> None:
    body, why = BAD[name]
    status, said = verdict(body, name)
    assert status != "verified" and why in said, (status, said)


def test_the_example_can_be_run() -> None:
    body = BAD["wrong"][0] + BAD["same"][0]
    for name in ("wrong", "same"):
        r = next(r for r in check(START + body, 5000) if r.name == name)
        example = r.failures[0].example
        space: dict[str, object] = {}
        exec(START + body, space)
        given = {k: eval(v) for k, v in example.items()}
        assert not (space[name](**given) is True or (name == "wrong" and space[name](**given) > 0)), example  # type: ignore[operator]


@pytest.mark.skipif(sys.version_info < (3, 12), reason="def f[T] is new in Python 3.12")
def test_new_syntax() -> None:
    source = '''
from pyproven import ensures

def last[T](xs: list[T], other: T) -> T:
    ensures(lambda r: len(xs) > 0 or r == other)
    return xs[len(xs) - 1] if xs else other

def use(n: int) -> int:
    ensures(lambda r: r == n)
    return last([], n) if n < 0 else last([1, n], 0)
'''
    got = {r.name: (r.status, r.message or [f.text for f in r.failures]) for r in check(source)}
    assert got["last"][0] == "verified" and got["use"][0] == "unsupported" and "empty list" in str(got["use"][1])
    for bad in ("def f[T: int](x: T)", "def f[len](x: len)", "def f[*T](x: int)", "def f[T: (int, str)](x: T)"):
        r = check(f"from pyproven import ensures\n\n{bad} -> int:\n    ensures(lambda r: r == 1)\n    return 1\n")[0]
        assert r.status == "unsupported", bad


def test_holds() -> None:
    space: dict[str, object] = {"__name__": "x"}
    assert holds(doubled_here, lambda x: x + 1, [1, 2]) == [2, 3]
    assert space


from collections.abc import Callable  # noqa: E402

from pyproven import ensures  # noqa: E402


def doubled_here(f: Callable[[int], int], xs: list[int]) -> list[int]:
    ensures(lambda r: all(r[i] == f(xs[i]) for i in range(len(xs))))
    return [f(x) for x in xs]
