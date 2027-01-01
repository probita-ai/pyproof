"""Functions that return functions."""

import pytest

from pyproven.verify import Report, check

HEAD = '''from collections.abc import Callable
from typing import TypeVar
from pyproven import decreases, ensures, invariant, modifies, old, raises, requires

T = TypeVar("T")


def adder(n: int) -> Callable[[int], int]:
    ensures(lambda f: lambda x: f(x) == x + n)
    return lambda x: x + n


def twice(f: Callable[[int], int]) -> Callable[[int], int]:
    ensures(lambda g: lambda x: g(x) == f(f(x)))
    return lambda x: f(f(x))


'''


def reports(source: str) -> dict[str, Report]:
    return {r.name: r for r in check(HEAD + source)}


def status(source: str, name: str = "f") -> str:
    return reports(source)[name].status


def test_the_examples() -> None:
    assert {r.status for r in reports("").values()} == {"verified"}


@pytest.mark.parametrize("promise, right", [("r == n + 6", True), ("r == n + 3", False)])
def test_using_what_is_returned(promise: str, right: bool) -> None:
    for body in ("return twice(adder(3))(n)", "h = twice(adder(3))\n    return h(n)", "g: Callable[[int], int] = adder(3)\n    h = twice(g)\n    return h(n)"):
        assert status(f"def f(n: int) -> int:\n    ensures(lambda r: {promise})\n    {body}\n") == ("verified" if right else "not proved"), body


def test_a_function_written_inside() -> None:
    source = '''def f(n: int) -> Callable[[int], int]:
    ensures(lambda g: lambda x: g(x) == CLAIM)
    def add(x: int) -> int:
        """Python looks at `m` when this is called."""
        return x + m
    m = n
    m = m + 1
    return add
'''
    assert status(source.replace("CLAIM", "x + n + 1")) == "verified"
    assert status(source.replace("CLAIM", "x + n")) == "not proved"
    assert status(source.replace("    return add", "    return lambda x: x + m").replace("CLAIM", "x + n + 1")) == "verified"


@pytest.mark.parametrize(
    "inner",
    [
        "    def add(x: int) -> int:\n        y = x\n        return y\n    return add\n",
        "    def add(x: int, y: int = 1) -> int:\n        return x\n    return add\n",
        "    def add(x: str) -> int:\n        return n\n    return add\n",
        "    def add(x: int) -> str:\n        return x\n    return add\n",
        "    def add(x: int) -> int:\n        return add(x)\n    return add\n",
        "    def add(x: int) -> int:\n        return x\n    def add(x: int) -> int:\n        return x + 1\n    return add\n",
        "    if n > 0:\n        def add(x: int) -> int:\n            return x\n    return add\n",
        "    return add\n    def add(x: int) -> int:\n        return x\n",
        "    def add(x: int) -> int:\n        return x\n    add = 3\n    return add\n",
        "    return [adder(n)][0]\n",
        "    return adder(n) if n > 0 else adder(0)\n",
        "    return len\n",
        "    return n\n",
        "    async def add(x: int) -> int:\n        return x\n    return add\n",
    ],
)
def test_not_supported(inner: str) -> None:
    assert status("def f(n: int) -> Callable[[int], int]:\n    ensures(lambda g: lambda x: g(x) == x)\n" + inner) == "unsupported"


@pytest.mark.parametrize(
    "body",
    [
        # Python sees these changes, as it looks at the variable only when the function is called.
        "    h = twice(lambda x: x + n)\n    n = 5\n    return h(0)\n",
        "    m = n\n    h = twice(lambda x: x + m)\n    m += 1\n    return h(0)\n",
        "    h = adder(0)\n    for i in range(3):\n        m = i\n        if i == 0:\n            h = twice(lambda x: x + m)\n    return h(0)\n",
        "    h = adder(0)\n    for i in range(3):\n        if i == 0:\n            h = twice(lambda x: x + i)\n    return h(0)\n",
        "    xs = [n]\n    h = twice(lambda x: x + len(xs))\n    xs.append(1)\n    return h(0)\n",
    ],
)
def test_late_changes(body: str) -> None:
    assert status(f"def f(n: int) -> int:\n    ensures(lambda r: r == 2 * n or r == 2 or r == 0)\n{body}") == "unsupported"


def test_a_variable_that_stays() -> None:
    assert status("def f(n: int) -> int:\n    ensures(lambda r: r == 2 * n + 2)\n    m = n + 1\n    h = twice(lambda x: x + m)\n    return h(0)\n") == "verified"


def test_what_can_change_after_the_end() -> None:
    assert status("def f(xs: list[int]) -> Callable[[int], bool]:\n    ensures(lambda g: lambda x: g(x) == (x in xs))\n    return lambda x: x in xs\n") == "unsupported"
    for made in ("lambda x: x + n", "add", "twice(lambda x: x + n)"):
        assert status(f"def f(n: int) -> Callable[[int], int]:\n    ensures(lambda g: lambda x: g(x) == x + n or g(x) == x + 2 * n)\n    def add(x: int) -> int:\n        return x + n\n    try:\n        return {made}\n    finally:\n        n = 0\n") == "unsupported"


def test_it_must_work_for_every_value() -> None:
    source = "def f(n: int) -> Callable[[int], int]:\n    ensures(lambda g: lambda x: x == 0 or g(x) == n // x)\n    return lambda x: BODY\n"
    assert status(source.replace("BODY", "n // x")) == "not proved"
    assert status(source.replace("BODY", "0 if x == 0 else n // x")) == "verified"
    given = "def half(n: int) -> int:\n    requires(n > 0)\n    ensures(lambda r: r == n // 2)\n    return n // 2\n\n\ndef f(n: int) -> Callable[[int], int]:\n    ensures(lambda g: lambda x: g(x) == x // 2)\n    return half\n"
    assert status(given) == "not proved"
    assert status(given.replace("    requires(n > 0)\n", "")) == "verified"


def test_one_that_may_not_end() -> None:
    both = "def a(x: int) -> int:\n    ensures(lambda r: r == 5)\n    return make()(x)\n\n\ndef make() -> Callable[[int], int]:\n    ensures(lambda g: lambda x: g(x) == 5)\n    return a\n"
    assert {reports(both)[n].status for n in ("a", "make")} == {"conditional"}


def test_promises_that_say_nothing() -> None:
    assert status("def f(n: int) -> Callable[[int], int]:\n    ensures(lambda g: lambda x: g(x) == g(x))\n    return lambda x: x\n") == "not proved"
    assert status("def f(n: int) -> Callable[[int], int]:\n    ensures(lambda g: lambda x, y: g(x) == y)\n    return lambda x: x\n") == "unsupported"
    assert status("def f(n: int) -> int:\n    ensures(lambda g: lambda x: g == x)\n    return n\n") == "unsupported"
    # What it works out must not fail for any value.
    assert status("def f(n: int) -> Callable[[int], int]:\n    ensures(lambda g: lambda x: n // x == g(x) or x == 0)\n    return lambda x: 0 if x == 0 else n // x\n") == "not proved"


def test_a_promise_for_some_values_only() -> None:
    source = "def small(n: int) -> Callable[[int], int]:\n    ensures(lambda g: lambda x: x > 9 or g(x) == n)\n    return lambda x: n if x < 10 else 0\n\n\ndef f(n: int) -> int:\n    ensures(lambda r: r == n)\n    return small(n)(AT)\n"
    assert status(source.replace("AT", "3")) == "verified"
    assert status(source.replace("AT", "30")) == "not proved"


def test_any_type() -> None:
    source = "def always(x: T) -> Callable[[int], T]:\n    ensures(lambda g: lambda i: g(i) == x)\n    return lambda i: x\n\n\ndef f(s: str) -> str:\n    ensures(lambda r: r == CLAIM)\n    return always(s)(4)\n"
    assert status(source.replace("CLAIM", "s"), "always") == "verified"
    assert status(source.replace("CLAIM", "s")) == "verified"
    assert status(source.replace("CLAIM", "'a'")) == "not proved"


def test_functions_are_not_compared() -> None:
    assert status("def f(n: int) -> bool:\n    ensures(lambda r: r)\n    return adder(n) == adder(n)\n") == "unsupported"


def test_a_generic_function_returns_one() -> None:
    source = "from collections.abc import Callable\nfrom typing import TypeVar\nfrom pyproven import ensures\n\nT = TypeVar('T')\n\n\ndef same(v: T) -> Callable[[T], bool]:\n    ensures(lambda f: lambda x: f(x) == (x == v))\n    return lambda x: x == v\n\n\ndef f(n: int) -> bool:\n    ensures(lambda r: r == (n == 3))\n    return same(3)(n)\n\n\ndef g(x: float) -> bool:\n    ensures(lambda r: r)\n    return same(x)(x)\n"
    assert {r.name: r.status for r in check(source)} == {"same": "verified", "f": "verified", "g": "unsupported"}
