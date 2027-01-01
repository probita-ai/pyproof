"""Classes that are not dataclasses."""

from pathlib import Path

import pytest

from pyproven.diff import compare
from pyproven.project import load
from pyproven.runtime import ContractError, holds
from pyproven.verify import Report, check, prove

HEAD = '''from contextlib import suppress
from dataclasses import dataclass, field
from typing import Generic, TypeVar
from pyproven import decreases, ensures, invariant, modifies, old, raises, requires

T = TypeVar("T")


class Counter:
    """Counts."""

    def __init__(self, n: int, step: int = 1) -> None:
        raises(ValueError, n < 0)
        ensures(lambda: self.n == n and self.step == step and self.seen == [])
        if n < 0:
            raise ValueError("no")
        self.n = n
        self.step = step
        self.seen: list[int] = []

    def add(self) -> int:
        modifies(self)
        ensures(lambda r: r == old(self.n) + self.step and self.n == r)
        ensures(lambda r: self.seen == old(self.seen) + [r])
        self.n += self.step
        self.seen.append(self.n)
        return self.n

    def same(self) -> "Counter":
        ensures(lambda r: r.n == self.n)
        return self

    @property
    def double(self) -> int:
        return self.n * 2

    def __repr__(self) -> str:
        return "a counter"


'''


def reports(source: str) -> dict[str, Report]:
    return {r.name: r for r in check(HEAD + source)}


def status(source: str, name: str = "f") -> str:
    return reports(source)[name].status


def test_the_class_itself() -> None:
    assert {n: r.status for n, r in reports("").items()} == dict.fromkeys(["Counter.__init__", "Counter.add", "Counter.same"], "verified")


@pytest.mark.parametrize(
    "body, result",
    [
        ("c = Counter(3)\n    return c.add()", 4),
        ("c = Counter(3, step=2)\n    c.add()\n    return c.n", 5),
        ("c = Counter(step=4, n=3)\n    c.add()\n    c.add()\n    return c.seen[1]", 11),
        ("c = Counter(3)\n    d = Counter(3)\n    c.add()\n    return d.n", 3),
        ("c = Counter(3)\n    d = c\n    c.add()\n    return d.n", 4),
        ("c = Counter(3)\n    c.same().add()\n    return c.n", 4),
        ("return Counter(3).n", 3),
        ("return Counter(3).add()", 4),
        ("cs = [Counter(1), Counter(2)]\n    cs[1].add()\n    return cs[0].n + cs[1].n", 4),
        ("try:\n        c = Counter(-1)\n    except ValueError:\n        return 9\n    return c.n", 9),
        ("c = Counter(1)\n    with suppress(ValueError):\n        c = Counter(-1)\n    return c.n", 1),
        ("c = Counter(Counter(5).n)\n    return c.n", 5),
        ("c = Counter(1)\n    c = Counter(c.add())\n    return c.n", 2),
        ("c: Counter | None = None\n    c = Counter(1)\n    return c.n", 1),
        ("c = Counter(1)\n    match c:\n        case Counter(n=k, step=1):\n            return k\n    return 0", 1),
        ("c = Counter(1)\n    for i in range(3):\n        invariant(c.n == 1)\n        c = Counter(1)\n    return c.n", 1),
        ("c = Counter(1)\n    if c:\n        return 7\n    return 0", 7),
    ],
)
def test_what_python_does(body: str, result: int) -> None:
    source = f"def f() -> int:\n    ensures(lambda r: r == WHAT)\n    {body}\n"
    names: dict[str, object] = {}
    exec(compile(HEAD + source, "<here>", "exec", dont_inherit=True), names)
    assert names["f"]() == result  # type: ignore[operator]
    found = {w: reports(source.replace("WHAT", str(w)))["f"] for w in (result, result + 1)}
    assert found[result].status == "verified", found
    assert found[result + 1].status == "not proved", found


@pytest.mark.parametrize(
    "body",
    [
        # Python compares these by identity.
        "return 1 if Counter(1) == Counter(1) else 0",
        "c = Counter(1)\n    return 1 if c != c else 0",
        "c = Counter(1)\n    return 1 if c in [c] else 0",
        "return 1 if [Counter(1)] == [Counter(1)] else 0",
        "return 1 if (1, Counter(1)) == (1, Counter(1)) else 0",
        "c: Counter | None = Counter(1)\n    d: Counter | None = None\n    return 1 if c == d else 0",
        "return Counter(1).double",
        "return Counter.n",
        "c = Counter(1)\n    c.other = 3\n    return c.n",
        "c = Counter(1)\n    c.add = 3\n    return c.n",
        "match Counter(1):\n        case Counter(k):\n            return k\n    return 0",
        "return Counter()",
        "return Counter(1, 2, 3).n",
        "return Counter('a').n",
        "return Counter(1, seen=[]).n",
        "return super().n",
        "return super().add()",
        "assert Counter(1).n == 1\n    return [Counter(i) for i in range(3)][0].n",
    ],
)
def test_what_is_refused(body: str) -> None:
    assert status(f"def f() -> int:\n    ensures(lambda r: r == 1)\n    {body}\n") == "unsupported"


def test_errors_of_init() -> None:
    assert status("def f(n: int) -> int:\n    ensures(lambda r: r == n)\n    return Counter(n).n\n") == "not proved"
    assert status("def f(n: int) -> int:\n    raises(ValueError, n < 0)\n    ensures(lambda r: r == n)\n    return Counter(n).n\n") == "verified"
    assert status("def f(n: int) -> int:\n    requires(n >= 0)\n    ensures(lambda r: r == n)\n    return Counter(n).n\n") == "verified"


def test_contracts_cannot_make_one() -> None:
    assert status("def f(n: int) -> int:\n    ensures(lambda r: r == Counter(1).n)\n    return 1\n") == "unsupported"


INIT = "class A:\n    x: int\n    y: int\n\n    def __init__(self, a: int) -> None:\n        ensures(lambda: self.x == a)\n        {}\n\n\ndef f(a: int) -> int:\n    ensures(lambda r: r == a)\n    return A(a).x\n"


@pytest.mark.parametrize(
    "body, result",
    [
        ("self.x = a\n        self.y = a", "verified"),
        ("self.x = a\n        self.y = self.x\n        self.x = self.y", "verified"),
        ("self.x, self.y = a, 0", "verified"),
        ("if a > 0:\n            self.x = a\n            self.y = 1\n        else:\n            self.y = 2\n            self.x = a", "verified"),
        ("self.y = 0\n        self.x = 0\n        while self.x < a:\n            invariant(self.x <= a or self.x == 0)\n            decreases(a - self.x)\n            self.x += 1\n        self.x = a", "verified"),
        ("self.x = a\n        while True:\n            self.y = 0\n            if a > 0:\n                break\n            a += 1", "verified"),
        ("self.y = 1\n        if a > 0:\n            self.x = a\n        elif a <= 0:\n            self.x = a", "verified"),
        ("self.y = 1\n        if a > 0:\n            self.x = a\n        elif a < 0:\n            self.x = a", "unsupported"),
        ("self.x = a + 1\n        self.y = a", "not proved"),
        ("self.x = a", "unsupported"),
        ("pass", "unsupported"),
        ("self.x = self.y\n        self.y = a", "unsupported"),
        ("self.x += a\n        self.y = a", "unsupported"),
        ("if a > 0:\n            self.y = 1\n        self.x = a", "unsupported"),
        ("self.x = a\n        for i in range(a):\n            self.y = i", "unsupported"),
        ("self.x = a\n        if a > 3:\n            return\n        self.y = a", "unsupported"),
        ("try:\n            self.x = a\n            z = 1 // a\n            self.y = z\n        except ZeroDivisionError:\n            pass", "unsupported"),
        ("me = self\n        me.x = a\n        me.y = a", "unsupported"),
        ("self.x = a\n        self.show()\n        self.y = a", "unsupported"),
        ("self.x = a\n        self.y = a\n        self.show()", "verified"),
        # The name is for another object now. The first one is filled in, and is the one that callers get.
        ("self.x = a\n        self.y = a\n        self = A(3)", "verified"),
        ("self = A(3)\n        self.x = a\n        self.y = a", "unsupported"),
        ("self.x = self.y = a", "unsupported"),
    ],
)
def test_init_gives_every_field_a_value(body: str, result: str) -> None:
    show = "    def show(self) -> int:\n        ensures(lambda r: r == self.y)\n        return self.y\n\n    def __init__"
    found = reports(INIT.format(body).replace("    def __init__", show))
    assert found["A.__init__"].status == result, found["A.__init__"]
    assert found["f"].status == ("verified" if result == "verified" else "conditional" if "A.__init__" in found["f"].message or "" else "unsupported"), found["f"]


@pytest.mark.parametrize("said", ["requires(self.x > 0)", "raises(ValueError, self.x < 0)", "decreases(self.x)", "ensures(lambda: self.x == old(self.x))", "ensures(lambda: old(self).x == 1)"])
def test_init_has_no_fields_before(said: str) -> None:
    assert reports(INIT.format("self.x = a\n        self.y = a").replace("        ensures(lambda: self.x == a)", f"        {said}"))["A.__init__"].status == "unsupported"


@pytest.mark.parametrize(
    "field",
    [
        "self.x = None",
        "self.x = n + 1",
        "self.x = []",
        "self.x: bytes = b''",
        "self.__x = n",
        "self.x: int = 1\n        self.x: str = ''",
        "self.m = n",
        "self.d: dict[float, int] = {}",
    ],
)
def test_fields_that_are_not_clear(field: str) -> None:
    source = f"class A:\n    def __init__(self, n: int) -> None:\n        ensures(lambda: self.n == n)\n        self.n = n\n        {field}\n\n    def m(self) -> int:\n        ensures(lambda r: r == self.n)\n        return self.n\n\n\ndef f(a: A) -> int:\n    ensures(lambda r: r == a.n)\n    return a.n\n"
    assert status(source) == "unsupported"


@pytest.mark.parametrize(
    "line",
    [
        "count = 0",
        "count: int = 0",
        "__slots__ = ('n',)",
        "def __eq__(self, other): return True",
        "def __bool__(self): return False",
        "def __len__(self): return 0",
        "def __getattr__(self, name): return 3",
        "def __getattribute__(self, name): return 3",
        "def __setattr__(self, name, value): pass",
        "def __new__(cls, n): return 3",
        "def __init_subclass__(cls): pass",
        "def n(self): return 3",
        "def get(self): return 3",
        "@other\n    def put(self): return 3",
        "class Inner: pass",
        "if True: pass",
        "def z(self, a=(get := 3)): pass",
    ],
)
def test_classes_that_do_something_else(line: str) -> None:
    source = f"class A:\n    def __init__(self, n: int) -> None:\n        ensures(lambda: self.n == n)\n        self.n = n\n\n    def get(self) -> int:\n        ensures(lambda r: r == self.n)\n        return self.n\n\n    {line}\n\n\ndef f(n: int) -> int:\n    ensures(lambda r: r == n)\n    return A(n).get()\n"
    assert status(source) == "unsupported"
    assert status(source.replace(line, "def other(self): return 3")) == "verified"


@pytest.mark.parametrize("line", ["Counter.add = other", "setattr(Counter, name, other)", "del Counter.add", "Counter.n = 3"])
def test_changed_classes(line: str) -> None:
    """Only the class itself cannot be used then, since many files keep something in their classes."""
    source = f"def f(n: int) -> int:\n    requires(n >= 0)\n    ensures(lambda r: r == n)\n    return Counter(n).n\n\n\ndef g(n: int) -> int:\n    ensures(lambda r: r == n)\n    return n\n\n\ndef change(other, name):\n    {line}\n"
    assert status(source) == "unsupported"
    assert status(source, "g") == "verified"


def test_changed_from_another_file(tmp_path: Path) -> None:
    (tmp_path / "pyproject.toml").write_text("")
    (tmp_path / "lib.py").write_text(HEAD)
    use = "from pyproven import ensures, requires\nfrom lib import Counter\n{}\n\ndef f(n: int) -> int:\n    requires(n >= 0)\n    ensures(lambda r: r == n)\n    return Counter(n).n\n"
    for extra, result in (("", "verified"), ("Counter.add = 3\n", "unsupported"), ("import lib\nlib.Counter.add = 3\n", "unsupported"), ("C = Counter\nsetattr(C, 'add', 3)\n", "unsupported"), ("Counter.__doc__ = ''\n", "verified")):
        file = tmp_path / "use.py"
        file.write_text(use.format(extra))
        [r] = prove(load(file.read_bytes(), file), 5000)
        assert r.status == result, (extra, r)


def test_generic() -> None:
    source = "class Box(Generic[T]):\n    def __init__(self, first: T) -> None:\n        ensures(lambda: self.items == [first])\n        self.items: list[T] = [first]\n\n    def put(self, x: T) -> None:\n        modifies(self)\n        ensures(lambda: self.items == old(self.items) + [x])\n        self.items.append(x)\n\n\ndef f(n: int) -> int:\n    ensures(lambda r: r == n)\n    MAKE\n    b.put(n)\n    return b.items[1]\n"
    for make, result in (("b = Box[int](1)", "verified"), ("b: Box[int] = Box(1)", "verified"), ("b = Box(1)", "unsupported"), ("b = Box[int]('a')", "unsupported"), ("b = Box[str]('a')", "unsupported")):
        assert status(source.replace("MAKE", make)) == result, make


def test_inside_other_things() -> None:
    source = '''@dataclass
class Shop:
    counter: Counter
    spare: list[Counter] = field(default_factory=list)


class Owner:
    def __init__(self, c: Counter) -> None:
        ensures(lambda: self.shop.counter.n == 2)
        self.shop: Shop = Shop(Counter(2))
        self.mine: dict[str, Counter] = {}

    def go(self) -> None:
        modifies(self)
        ensures(lambda: self.shop.counter.n == old(self.shop.counter.n) + old(self.shop.counter.step))
        self.shop.counter.add()


def f() -> int:
    ensures(lambda r: r == WHAT)
    o = Owner(Counter(9))
    o.shop.counter.step = 3
    o.go()
    return o.shop.counter.n
'''
    assert {r.status for r in reports(source.replace("WHAT", "5")).values()} == {"verified"}
    assert status(source.replace("WHAT", "3")) == "not proved"
    assert status(source.replace("self.shop: Shop = Shop(Counter(2))", "self.shop: Shop = Shop(c)"), "Owner.__init__") == "unsupported"


def test_with() -> None:
    source = '''class Lock:
    def __init__(self) -> None:
        ensures(lambda: not self.held)
        self.held = False

    def __enter__(self) -> "Lock":
        requires(not self.held)
        modifies(self)
        ensures(lambda r: r.held)
        self.held = True
        return self

    def __exit__(self, *args) -> None:
        modifies(self)
        ensures(lambda: not self.held)
        self.held = False


def f() -> bool:
    ensures(lambda r: r == WHAT)
    lock = Lock()
    with lock as same:
        inside = same.held
    return inside and not lock.held
'''
    assert {r.status for r in reports(source.replace("WHAT", "True")).values()} == {"verified"}
    assert status(source.replace("WHAT", "False")) == "not proved"


def test_arguments_are_not_shared() -> None:
    source = "class A:\n    def __init__(self, xs: list[int]) -> None:\n        ensures(lambda: self.xs == xs)\n        self.xs = COPY\n\n\ndef f(xs: list[int]) -> int:\n    modifies(xs)\n    ensures(lambda r: r == len(old(xs)))\n    a = A(xs)\n    xs.append(1)\n    return len(a.xs)\n"
    assert status(source.replace("COPY", "list(xs)")) == "verified"
    assert status(source.replace("COPY", "xs"), "A.__init__") == "unsupported"


def test_init_that_changes_an_argument() -> None:
    source = "class A:\n    def __init__(self, xs: list[int]) -> None:\n        modifies(xs)\n        ensures(lambda: self.n == len(old(xs)) and xs == old(xs) + [1])\n        self.n: int = len(xs)\n        xs.append(1)\n\n\ndef f(xs: list[int]) -> int:\n    modifies(xs)\n    ensures(lambda r: r == WHAT)\n    a = A(xs)\n    return len(xs) - a.n\n"
    assert status(source.replace("WHAT", "1")) == "verified"
    assert status(source.replace("WHAT", "0")) == "not proved"
    assert status(source.replace("    modifies(xs)\n    ensures", "    ensures").replace("WHAT", "1")) == "unsupported"


def test_diff() -> None:
    assert {c.status for c in compare(HEAD.encode(), HEAD.encode(), 5000)} == {"ok"}
    for a, b, name in (
        ("self.n == n and self.step == step", "self.n == n", "Counter.__init__"),
        ("self.n == r)", "True)", "Counter.add"),
    ):
        assert a in HEAD
        assert {c.name: c.status for c in compare(HEAD.encode(), HEAD.replace(a, b, 1).encode(), 5000)}[name] == "weaker"
    more = HEAD.replace("        raises(ValueError, n < 0)", "        requires(n < 100)\n        raises(ValueError, n < 0)")
    assert {c.name: c.status for c in compare(HEAD.encode(), more.encode(), 5000)}["Counter.__init__"] == "weaker"
    assert {c.name: c.status for c in compare(more.encode(), HEAD.encode(), 5000)}["Counter.__init__"] == "ok"


def test_holds() -> None:
    from tests_plain_here import Bad, Counter, looks

    c = holds(Counter, 3)
    assert c.n == 3 and holds(c.add) == 4
    assert holds(looks, c) == 4
    with pytest.raises(ContractError):
        holds(Bad, 3)
    with pytest.raises(ContractError, match="changes c"):
        holds(looks, Counter(99))
    with pytest.raises(ContractError, match="changes c"):
        holds(looks, Counter(98), [Counter(1)])


def test_counterexamples() -> None:
    r = reports("class A:\n    def __init__(self, n: int) -> None:\n        ensures(lambda: self.n > 0)\n        self.n = n\n\n\ndef f(c: Counter) -> int:\n    ensures(lambda r: r > 0)\n    return c.n\n")
    assert list(r["A.__init__"].failures[0].example) == ["n"]
    assert r["f"].failures[0].example["c"].startswith("<Counter n=")


def test_types_that_are_plain_to_see() -> None:
    source = "class A:\n    def __init__(self, xs: list[int]) -> None:\n        ensures(lambda: self.best == -1 and self.xs == xs and self.low == -0.5)\n        self.best = -1\n        self.low = -0.5\n        self.xs = xs.copy()\n"
    assert status(source, "A.__init__") == "verified"


def test_holds_with_something_in_itself() -> None:
    from tests_plain_here import Counter, looks

    c = Counter(1)
    c.me = [c]  # type: ignore[attr-defined]
    assert holds(looks, c) == 1
