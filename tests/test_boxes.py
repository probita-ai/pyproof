"""Generic classes."""

from pathlib import Path

import pytest

from pyproven.diff import compare
from pyproven.project import load
from pyproven.verify import Report, check, prove

HEAD = '''from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Generic, TypeVar
from pyproven import decreases, ensures, invariant, modifies, old, raises, requires

T = TypeVar("T")
U = TypeVar("U")
K = TypeVar("K")


@dataclass
class Stack(Generic[T]):
    items: list[T] = field(default_factory=list)

    def push(self, x: T) -> None:
        modifies(self)
        ensures(lambda: self.items == old(self.items) + [x])
        self.items.append(x)

    def top(self) -> T:
        requires(len(self.items) > 0)
        ensures(lambda r: len(self.items) > 0)
        return self.items[-1]

    def size(self) -> int:
        ensures(lambda r: r == len(self.items))
        return len(self.items)

    def turned(self, f: Callable[[T], U]) -> "Stack[U]":
        ensures(lambda r: len(r.items) == len(self.items) and all(r.items[i] == f(self.items[i]) for i in range(len(self.items))))
        return Stack([f(x) for x in self.items])


@dataclass(frozen=True)
class Pair(Generic[K, T]):
    key: K
    value: T


'''


def reports(source: str) -> dict[str, Report]:
    return {r.name: r for r in check(HEAD + source)}


def status(source: str, name: str = "f") -> str:
    return reports(source)[name].status


def test_the_class_itself() -> None:
    found = reports("")
    # A promise that says nothing about the result is fine, as long as some result would break it. This one never could.
    assert {n: r.status for n, r in found.items()} == {"Stack.push": "verified", "Stack.top": "not proved", "Stack.size": "verified", "Stack.turned": "verified"}


@pytest.mark.parametrize("make", ["s: Stack[int] = Stack()", "s: Stack[int] = Stack([])", "s = Stack[int]()", "s = Stack[int](items=[])", "s = Stack([n])\n    s.items.clear()"])
@pytest.mark.parametrize("promise, right", [("r == n", True), ("r == n + 1", False)])
def test_ways_to_make_one(make: str, promise: str, right: bool) -> None:
    source = f"def f(n: int) -> int:\n    ensures(lambda r: {promise})\n    {make}\n    s.push(n)\n    return s.items[0]\n"
    assert status(source) == ("verified" if right else "not proved")


@pytest.mark.parametrize(
    "line",
    [
        "s = Stack()",
        "s = Stack([])",
        "s: Stack = Stack()",
        "s: Stack[int, int] = Stack()",
        "s: Stack[list[int]] = Stack()",
        "s: Stack[int | None] = Stack()",
        "s: Stack[Stack[int]] = Stack()",
        "s = Stack[int](['a'])",
        "s: Stack[int] = Stack(['a'])",
        "s: Stack[int] = Stack[str]()",
        "s = Stack[int]()\n    s.push('a')",
        "s = Stack[int]()\n    t: Stack[str] = s",
        "p = Pair(1)",
        "p: Pair[int, str] = Pair('a', 1)",
    ],
)
def test_types_that_do_not_fit(line: str) -> None:
    assert status(f"def f(n: int) -> int:\n    ensures(lambda r: r == n)\n    {line}\n    return n\n") == "unsupported"


def test_more_than_one_variable() -> None:
    source = "def f(p: Pair[T, U]) -> Pair[U, T]:\n    ensures(lambda r: r.key == p.value and r.value == p.key)\n    return Pair(ARGS)\n\n\ndef g(n: int, s: str) -> str:\n    ensures(lambda r: r == s)\n    return f(Pair(n, s)).key\n"
    assert {status(source.replace("ARGS", "p.value, p.key"), n) for n in ("f", "g")} == {"verified"}
    assert status(source.replace("ARGS", "p.key, p.value")) == "unsupported"


def test_fields_of_another_generic_class() -> None:
    source = '''@dataclass
class Shelf(Generic[U]):
    left: Stack[U]
    right: Stack[U]
    by_name: dict[str, U] = field(default_factory=dict)

    def move(self) -> None:
        requires(len(self.left.items) > 0)
        modifies(self)
        ensures(lambda: self.right.items == old(self.right.items) + [old(self.left.items)[-1]])
        ensures(lambda: len(self.left.items) == len(old(self.left.items)) - 1)
        x = self.left.items.pop()
        self.right.push(x)


def f(n: int) -> int:
    ensures(lambda r: r == CLAIM)
    s = Shelf(Stack([n]), Stack[int]())
    s.move()
    return s.right.items[0]
'''
    assert status(source.replace("CLAIM", "n"), "Shelf.move") == "verified"
    assert status(source.replace("CLAIM", "n")) == "verified"
    assert status(source.replace("CLAIM", "n + 1")) == "not proved"


def test_floats_are_not_compared() -> None:
    source = "@dataclass\nclass Bag(Generic[T]):\n    items: list[T]\n\n    def has(self, x: T) -> bool:\n        ensures(lambda r: r == (x in self.items))\n        return x in self.items\n\n    def size(self) -> int:\n        ensures(lambda r: r == len(self.items))\n        return len(self.items)\n\n\ndef f(x: float) -> int:\n    ensures(lambda r: r == 1)\n    return 1 if Bag([x]).CALL else 2\n"
    assert status(source.replace("CALL", "has(x)")) == "unsupported"
    assert status(source.replace("CALL", "size() == 1")) == "verified"
    assert status("def f(x: float) -> bool:\n    ensures(lambda r: r)\n    return Stack([x]) == Stack([x])\n") == "unsupported"


def test_keys() -> None:
    source = "@dataclass\nclass Index(Generic[K, T]):\n    at: dict[K, T] = field(default_factory=dict)\n\n    def add(self, k: K, x: T) -> None:\n        modifies(self)\n        ensures(lambda: self.at[k] == x and len(self.at) >= len(old(self.at)))\n        self.at[k] = x\n\n\ndef f(n: TYPE) -> int:\n    ensures(lambda r: r == 5)\n    i: Index[TYPE, int] = Index()\n    i.add(n, 5)\n    return i.at[n]\n"
    assert status(source, "Index.add") == "verified"
    assert status(source.replace("TYPE", "str")) == "verified"
    assert status(source.replace("TYPE", "float")) == "unsupported"


@pytest.mark.parametrize("base", ["Generic[int]", "Generic[T, int]", "Generic", "Stack[T]", "Generic[T], Stack[T]"])
def test_bases_that_are_not_supported(base: str) -> None:
    assert status(f"@dataclass\nclass C({base}):\n    x: int\n\n\ndef f(c: C[int]) -> int:\n    ensures(lambda r: r == c.x)\n    return c.x\n") == "unsupported"


def test_new_syntax() -> None:
    source = '''from dataclasses import dataclass, field
from pyproven import ensures, modifies, old


@dataclass
class Box[A]:
    items: list[A] = field(default_factory=list)

    def put(self, x: A) -> None:
        modifies(self)
        ensures(lambda: self.items == old(self.items) + [x])
        self.items.append(x)

    def both[B](self, x: A, y: B) -> tuple[B, A]:
        ensures(lambda r: r == (y, x))
        return y, x


def f(n: int) -> int:
    ensures(lambda r: r == n)
    b = Box[int]()
    b.put(n)
    return b.both(b.items[0], "a")[1]
'''
    try:
        compile(source, "", "exec")
    except SyntaxError:
        pytest.skip("needs Python 3.12")
    assert {r.status for r in check(source)} == {"verified"}
    same = compare(source.encode(), source.encode(), 5000)
    assert {c.status for c in same} == {"ok"}, same


def test_diff() -> None:
    good = [c for c in compare(HEAD.encode(), HEAD.encode(), 5000) if c.name != "Stack.top"]
    assert {c.status for c in good} == {"ok"}, good
    weak = HEAD.replace("self.items == old(self.items) + [x]", "len(self.items) == len(old(self.items)) + 1")
    assert {c.name: c.status for c in compare(HEAD.encode(), weak.encode(), 5000)}["Stack.push"] == "weaker"


def test_another_file(tmp_path: Path) -> None:
    (tmp_path / "pyproject.toml").write_text("")
    (tmp_path / "boxes.py").write_text(HEAD)
    use = "from pyproven import ensures\n{}\n\n\ndef f(n: int) -> int:\n    ensures(lambda r: r == n)\n    s: {}[int] = {}()\n    s.push(n)\n    return {}[int]([s.items[0]]).items[0]\n"
    for how, name in (("from boxes import Stack", "Stack"), ("import boxes", "boxes.Stack"), ("from boxes import Stack as S", "S")):
        file = tmp_path / "use.py"
        file.write_text(use.format(how, name, name, name))
        [r] = prove(load(file.read_bytes(), file), 5000)
        assert r.status == "verified", (how, r)
