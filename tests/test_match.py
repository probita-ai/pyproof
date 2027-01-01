"""`match`, `with`, and comparing texts, next to what Python does.

With EVERY=1 in the environment, all patterns are tried with all values, which takes some minutes.
"""

import itertools
import os
from typing import Any

import pytest

from pyproven.verify import check

HEAD = '''
from contextlib import suppress
import contextlib
from dataclasses import dataclass
from pyproven import ensures, invariant, modifies, old, raises, requires


@dataclass(frozen=True)
class P:
    x: int
    y: str = "a"


@dataclass
class Box:
    n: int
    xs: list[int]


'''

VALUES = {
    "int": ["0", "1", "-1", "7"],
    "bool": ["True", "False"],
    "str": ["''", "'a'", "'ab'"],
    "float": ["0.0", "1.0", "float('nan')"],
    "int | None": ["None", "0", "1"],
    "bool | None": ["None", "True", "False"],
    "P | None": ["None", "P(1)", "P(0, 'b')"],
    "P": ["P(1)", "P(0, 'b')", "P(1, 'b')"],
    "Box": ["Box(1, [])", "Box(0, [1, 7])"],
    "list[int]": ["[]", "[0]", "[1]", "[1, 0]", "[0, 1, 7]", "[1, 1, 1, 1]"],
    "list[int] | None": ["None", "[]", "[1, 7]"],
    "list[list[int]]": ["[]", "[[]]", "[[1], [7, 1]]"],
    "tuple[int, int]": ["(0, 1)", "(1, 1)"],
    "tuple[int, str, bool]": ["(1, 'a', True)", "(0, 'b', False)"],
    "set[int]": ["set()", "{1}"],
    "dict[str, int]": ["{}", "{'a': 1}"],
}
PATTERNS = [
    "_", "None", "True", "False", "0", "1", "-1", "1.0", "'a'", "''", "0 | 1", "None | 0", "int()", "int(1)", "int() | str()", "bool()", "str()", "str('a')", "float()", "list()", "dict()", "set()", "tuple()",
    "[]", "[_]", "[1]", "[1, _]", "[_, *_]", "[*_, 1]", "[1, *_, 1]", "[_, _, _]", "(0, _) | (_, 1)", "[*_]", "[[1], *_]", "[[], *_]", "[[*_, 1]]", "[1, str(), True]", "[int(), int()]",
    "P()", "P(1)", "P(1, 'a')", "P(y='b')", "P(x=0 | 1, y='b')", "P(1, y='a')", "Box()", "Box(1)", "Box(xs=[])", "Box(0, [1, *_])", "Box(1, []) | Box(0, _)",
    "[P(), *_]", "(_, 'a', _)", "{}",
]  # fmt: skip
# Patterns that give names to things, and a number made of those.
NAMED = [
    ("x", "1"), ("int(x)", "x"), ("int() as x", "x"), ("(0 | 1) as x", "x"), ("[x]", "x"), ("[x, *_]", "x"), ("[*_, x]", "x"), ("[x, *_, y]", "x * 10 + y"), ("[_, *rest]", "len(rest)"), ("[*rest, _]", "len(rest) * 10 + (rest[0] if rest else 5)"),
    ("[_, *rest, 1]", "len(rest)"), ("[*rest]", "len(rest)"), ("[1, *rest]", "sum_of(rest)"), ("(x, y)", "x * 10 + y"), ("(x, 'a', _)", "x"), ("(0, x) | (x, 0)", "x"), ("[0, x] | [x]", "x"), ("P(x)", "x"), ("P(x=n, y='b')", "n"), ("Box(n, [a, *_])", "n * 10 + a"),
    ("Box(xs=[*_, a])", "a"), ("[[x, *_], *_]", "x"), ("[[x], [y, *_]]", "x * 10 + y"), ("[*_, [*_, x]]", "x"), ("list(x)", "len(x)"), ("str(x)", "len(x)"), ("str() as x", "len(x)"), ("[x, y] as both", "x + len(both)"), ("bool(x)", "1 if x else 2"),
    ("int(x) | str(x)", "1 if x else 2"), ("str(x) | int(x)", "1 if x else 2"), ("[x] | x", "1 if x else 2"), ("(x, _) | (x, _, _)", "x"), ("(x, _, _) | (_, x)", "x"), ("[x, _] | P(x) | int(x)", "x"), ("[[x]] | [x]", "1 if x else 2"),
    ("None as x", "1 if x is None else 2"), ("_ as x", "1 if x else 2"), ("(None | 0) as x", "1 if x is None else 2"), ("(1 | None) as x", "1 if x is None else 2"), ("(0 | _) as x", "1 if x else 2"), ("P() as x", "x.x"), ("(None | P()) as x", "1 if x is None else 2"),
    ("P(x, x=_)", "x"), ("Box(x, n=1)", "x"), ("[_ as x, *_]", "1 if x else 2"), ("[] | [_] as x", "len(x)"),
]  # fmt: skip


def some(xs: Any) -> list[Any]:
    return list(xs) if os.environ.get("EVERY") else list(xs)[::7]


def sum_of(xs: list[int]) -> int:
    return len(xs) * 100 + (xs[-1] if xs else 0)


SUM = '''def sum_of(xs: list[int]) -> int:
    ensures(lambda r: r == len(xs) * 100 + (xs[-1] if len(xs) > 0 else 0))
    return len(xs) * 100 + (xs[-1] if xs else 0)


'''


def python(body: str, t: str, value: str) -> Any:
    env: dict[str, Any] = {}
    exec("from contextlib import suppress\nimport contextlib\nfrom dataclasses import dataclass\n" + HEAD.split("requires\n", 1)[1], env)
    env["sum_of"] = sum_of
    exec(f"def f(v):\n{body}", env)
    return env["f"](eval(value, env))


def asked(t: str, value: str) -> str:
    """That a parameter has this value, as far as contracts can say it."""
    if value == "float('nan')":
        return "v != v"
    if value == "None":
        return "v is None"
    if value == "set()":
        return "len(v) == 0"
    if value == "[[]]":
        return "len(v) == 1 and len(v[0]) == 0"
    return f"v == {value}"


def agree(body: str, t: str, value: str) -> str:
    """Python's answer is proved, or the code is refused. Another answer is never proved."""
    got = python(body, t, value)
    answer = {}
    for claim in (f"r == {got}", f"r != {got}"):
        [r] = check(f"{HEAD}{SUM}def f(v: {t}) -> int:\n    requires({asked(t, value)})\n    ensures(lambda r: {claim})\n{body}", 3000, {"f"})
        answer[claim[2:4]] = r
    assert answer["!="].status != "verified", (body, value, got)
    assert answer["=="].status in ("verified", "unsupported"), (body, value, got, answer["=="])
    return answer["=="].status


@pytest.mark.parametrize("t", VALUES)
def test_every_pattern_with_every_value(t: str) -> None:
    done = 0
    for p, value in some(itertools.product(PATTERNS, VALUES[t])):
        body = f"    match v:\n        case {p}:\n            return 1\n" + ("" if p == "_" else "        case _:\n            return 2\n") + "    return 3\n"
        done += agree(body, t, value) == "verified"
    assert done >= 5


@pytest.mark.parametrize("t", VALUES)
def test_names_in_patterns(t: str) -> None:
    done = 0
    for (p, x), value in some(itertools.product(NAMED, VALUES[t])):
        for guard, first in (("", ""), (f" if {x} != 1", ""), ("", "    x = 5\n")):
            last = "" if p in ("x", "[x] | x", "_ as x", "(0 | _) as x") and not guard else f"        case _:\n            return -2{' * x' if first else ''}\n"
            body = f"{first}    match v:\n        case {p}{guard}:\n            return {x}\n{last}    return 3\n"
            try:
                done += agree(body, t, value) == "verified"
            except TypeError:
                # Python cannot do this with the value either, such as the length of a number.
                continue
    assert done >= 1 or not os.environ.get("EVERY")


def one(source: str, name: str = "f") -> Any:
    [r] = [x for x in check(HEAD + source) if x.name == name]
    return r


def test_cases_go_on_after_an_if_that_is_false() -> None:
    assert one('''def f(a: int, b: int) -> int:
    ensures(lambda r: r == (1 if a > 0 and b > 0 else 2 if a > 0 else 3 if b > 5 else 4))
    match (a, b):
        case (x, y) if x > 0 and y > 0:
            return 1
        case (x, _) if x > 0:
            return 2
        case (_, y) if y > 5:
            return 3
    return 4
''').status == "verified"


def test_a_name_keeps_its_value_when_the_if_is_false() -> None:
    source = '''def f(a: int) -> int:
    ensures(lambda r: r == CLAIM)
    x = 0
    match a:
        case x if x > 10:
            return 1
    return x
'''
    assert one(source.replace("CLAIM", "(1 if a > 10 else a)")).status == "verified"
    assert one(source.replace("CLAIM", "(1 if a > 10 else 0)")).status == "not proved"


def test_a_missing_case_is_found() -> None:
    r = one('''def f(a: bool | None) -> int:
    ensures(lambda r: r > 0)
    match a:
        case True:
            return 1
        case None:
            return 2
''')
    assert r.status == "not proved" and r.failures[0].example == {"a": "False"}


@pytest.mark.parametrize(
    "body",
    [
        "    match xs:\n        case [a, *rest]:\n            rest.append(1)\n",
        "    match g:\n        case [row, *_]:\n            row.append(1)\n",
        "    match g:\n        case [_, *rest]:\n            rest[0].append(1)\n",
        "    match (list(xs), 1):\n        case (ys, _) as t:\n            ys.append(1)\n            n = len(t[0])\n",
        "    match xs:\n        case ys if ys.pop() > 0:\n            n = 1\n",
    ],
)
def test_parts_are_not_changed_unseen(body: str) -> None:
    source = f"def f(xs: list[int], g: list[list[int]]) -> int:\n    modifies(xs, g)\n    requires(len(xs) > 0 and len(g) > 1)\n    ensures(lambda r: len(g[0]) == len(old(g)[0]) and len(g[1]) == len(old(g)[1]) and r == 0 and len(xs) == len(old(xs)))\n    n = 0\n{body}    return n\n"
    r = one(source)
    # The first one makes a new list, so the promise is kept.
    assert r.status == ("verified" if "rest.append" in body else "unsupported"), r


def test_match_on_any_type() -> None:
    source = '''from typing import TypeVar
T = TypeVar("T")


def f(xs: list[T], other: T) -> T:
    ensures(lambda r: r == (xs[0] if len(xs) > 0 else other))
    match xs:
        case [x, *_]:
            return x
        case _:
            return other
'''
    assert one(source).status == "verified"
    assert one(source.replace("[x, *_]", "[1 as x, *_]")).status == "unsupported"


# ---- with ----

LOCK = '''@dataclass
class Lock:
    held: bool = False
    n: int = 0

    def __enter__(self) -> "Lock":
        requires(not self.held)
        modifies(self)
        ensures(lambda r: self.held and r.held)
        self.held = True
        return self

    def __exit__(self, kind, error, trace) -> None:
        modifies(self)
        ensures(lambda: not self.held)
        self.held = False

    def add(self, k: int) -> "Lock":
        modifies(self)
        ensures(lambda r: self.n == old(self.n) + k)
        self.n += k
        return self


'''


def test_with_runs_exit_however_the_body_is_left() -> None:
    r = one(LOCK + '''def f(k: Lock, xs: list[int], i: int) -> int:
    requires(not k.held)
    modifies(k)
    raises(IndexError, not 0 <= i < len(xs))
    ensures(lambda r: not k.held and r == (0 if xs[i] == 5 else xs[i]) and k.n == old(k.n) + 1)
    with k as same:
        same.n += 1
        if not 0 <= i < len(xs):
            raise IndexError
        for x in xs:
            invariant(k.held and k.n == old(k.n) + 1)
            if x == 5 and xs[i] == 5:
                return 0
        return 0 if xs[i] == 5 else xs[i]
''')
    assert r.status == "verified", r


@pytest.mark.parametrize(
    "promise, right",
    [("not k.held", True), ("k.held", False), ("k.n == old(k.n) + 2", True), ("k.n == old(k.n)", False)],
)
def test_with_changes_the_object_itself(promise: str, right: bool) -> None:
    r = one(LOCK + f"def f(k: Lock) -> None:\n    requires(not k.held)\n    modifies(k)\n    ensures(lambda: {promise})\n    with k as a:\n        a.add(1).add(1)\n")
    assert (r.status == "verified") == right


def test_entering_twice_breaks_requires() -> None:
    assert one(LOCK + "def f(k: Lock) -> None:\n    requires(not k.held)\n    modifies(k)\n    ensures(lambda: not k.held)\n    with k:\n        with k:\n            k.n += 1\n").status == "not proved"
    assert one(LOCK + "def f(k: Lock, j: Lock) -> None:\n    requires(not k.held and not j.held)\n    modifies(k, j)\n    ensures(lambda: not k.held and not j.held)\n    with k, j as x:\n        x.n += 1\n").status == "verified"


def test_another_object_under_the_same_name() -> None:
    source = LOCK + "def f(k: Lock) -> None:\n    requires(not k.held)\n    modifies(k)\n    ensures(lambda: CLAIM)\n    with k:\n        k = Lock(True)\n        k.n = 5\n"
    assert one(source.replace("CLAIM", "not k.held")).status == "verified"


def test_what_is_returned_is_changed_by_exit() -> None:
    source = '''@dataclass
class Keeper:
    xs: list[int]

    def __enter__(self) -> int:
        ensures(lambda r: r == len(self.xs))
        return len(self.xs)

    def __exit__(self, *args) -> None:
        modifies(self)
        ensures(lambda: len(self.xs) == 0)
        self.xs.clear()


def f(k: Keeper) -> list[int]:
    modifies(k)
    ensures(lambda r: len(r) == CLAIM)
    with k as n:
        return RESULT
'''
    assert one(source.replace("CLAIM", "len(old(k.xs))").replace("RESULT", "k.xs")).status == "unsupported"
    assert one(source.replace("CLAIM", "len(old(k.xs))").replace("RESULT", "list(k.xs)")).status == "verified"
    assert one(source.replace("CLAIM", "0").replace("RESULT", "list(k.xs)")).status == "not proved"


@pytest.mark.parametrize("args, why", [("self, kind, error, trace) -> bool", "hide an error"), ("self) -> None", "__exit__(self, kind"), ("self, a, b=1, c=2) -> None", "__exit__(self, kind"), ("self, *args)", "hide an error")])
def test_an_exit_that_is_not_plain(args: str, why: str) -> None:
    source = LOCK.replace("self, kind, error, trace) -> None", args) + "def f(k: Lock) -> None:\n    requires(not k.held)\n    modifies(k)\n    ensures(lambda: not k.held)\n    with k:\n        pass\n"
    r = one(source)
    assert r.status == "unsupported" and why in str(r.message)


def test_exit_cannot_use_the_error() -> None:
    r = one(LOCK.replace("self.held = False\n", "self.held = error is not None\n"), "Lock.__exit__")
    assert r.status == "unsupported"


@pytest.mark.parametrize("call", ["suppress(KeyError)", "contextlib.suppress(KeyError)", "suppress(IndexError, KeyError)", "suppress(LookupError)"])
def test_suppress(call: str) -> None:
    source = f"def f(d: dict[str, int], k: str) -> int:\n    ensures(lambda r: r == (d[k] if k in d else 0))\n    with {call}:\n        return d[k]\n    return 0\n"
    assert one(source).status == "verified"
    assert one(source.replace("KeyError", "ValueError").replace("LookupError", "ValueError")).status == "not proved"


def test_a_suppress_of_another_kind() -> None:
    assert one("def f(d: dict[str, int], k: str, suppress: int) -> int:\n    ensures(lambda r: r == (d[k] if k in d else 0))\n    with suppress(KeyError):\n        return d[k]\n    return 0\n").status == "unsupported"
    assert one('def f(k: str) -> int:\n    ensures(lambda r: r == 0)\n    with open(k) as x:\n        return 0\n').status == "unsupported"


# ---- results that are the object itself ----


def test_a_result_that_is_the_object() -> None:
    source = LOCK + "def f(k: Lock) -> Lock:\n    modifies(k)\n    ensures(lambda r: k.n == CLAIM)\n    a = k.add(1)\n    a.n += 5\n    return a\n"
    assert one(source.replace("CLAIM", "old(k.n) + 6")).status == "verified"
    assert one(source.replace("CLAIM", "old(k.n) + 1")).status == "not proved"
    # Callers must not take it for a new one.
    caller = source.replace("CLAIM", "old(k.n) + 6") + "\n\ndef g(k: Lock) -> None:\n    modifies(k)\n    ensures(lambda: k.n == old(k.n) + 6)\n    b = f(k)\n    b.n = 0\n"
    assert one(caller, "g").status == "unsupported"


def test_the_object_itself_inside_another_one() -> None:
    source = LOCK + "def f(ks: list[Lock]) -> None:\n    modifies(ks)\n    requires(len(ks) > 0)\n    ensures(lambda: ks[0].n == old(ks)[0].n + 1)\n    a = ks[0].add(1)\n    a.n = 0\n"
    assert one(source).status == "unsupported"


# ---- texts ----


def test_texts_in_order() -> None:
    words = ["", "a", "b", "ab", "aa", "Z", "é", "\U0001f600", "a\0"]
    for a, b in itertools.product(words, words):
        for op in ("<", "<=", ">", ">="):
            truth = eval(f"a {op} b")
            [r] = check(f"{HEAD}def f(a: str, b: str) -> bool:\n    requires(a == {a!r} and b == {b!r})\n    ensures(lambda r: r == {truth})\n    return a {op} b\n", 3000, {"f"})
            assert r.status == "verified", (a, op, b)


def test_the_smaller_text() -> None:
    assert one("def f(a: str, b: str) -> str:\n    ensures(lambda r: r <= a and r <= b and (r == a or r == b))\n    return a if a < b else b\n").status == "verified"
    assert one("def f(a: str, b: str) -> str:\n    ensures(lambda r: r < a or r < b)\n    return a if a < b else b\n").status == "not proved"


@pytest.mark.parametrize("use", ["len(list(x))", "len(set(x) | x)", "sum_of(list(x))"])
def test_a_copy_after_a_check_for_none(use: str) -> None:
    t = "set[int]" if "set" in use else "list[int]"
    r = one(f"{SUM}def f(x: {t} | None) -> int:\n    ensures(lambda r: r >= 0 or r < 0 and x is not None)\n    if x is None:\n        return 0\n    n = 0\n    for y in x:\n        n += 1\n    return {use}\n")
    assert r.status in ("verified", "not proved") if "|" not in use else r.status == "unsupported", r


LOCKS = '''@dataclass
class Lock:
    held: bool = False

    def __enter__(self) -> None:
        requires(not self.held)
        modifies(self)
        ensures(lambda: self.held)
        self.held = True

    def __exit__(self, kind, error, trace) -> None:
        modifies(self)
        ensures(lambda: not self.held)
        self.held = False


@dataclass
class Shop:
    lock: Lock
    sold: int = 0

    def other(self) -> None:
        modifies(self)
        ensures(lambda: self.lock.held)
        self.lock = Lock(True)


@dataclass
class Town:
    shop: Shop


def f(s: Shop, t: Town) -> bool:
    requires(not s.lock.held and not t.shop.lock.held)
    modifies(s, t)
    ensures(lambda r: r)
    with WHAT:
        BODY
    return not s.lock.held and not t.shop.lock.held


'''


@pytest.mark.parametrize(
    "what, body, result",
    [
        ("s.lock", "s.sold += 1", "verified"),
        ("s.lock", "assert s.lock.held", "verified"),
        ("t.shop.lock", "t.shop.sold += 1", "verified"),
        ("s.lock, t.shop.lock", "s.sold = t.shop.sold", "verified"),
        ("s.lock", "if s.sold > 3:\n            return True", "verified"),
        ("s.lock", "return s.lock.held", "verified"),
        ("s.lock", "return not s.lock.held", "not proved"),
        # Python ends the one it started with.
        ("s.lock", "s.lock = Lock(True)", "unsupported"),
        ("s.lock", "s.other()", "unsupported"),
        ("s.lock", "s = Shop(Lock())", "unsupported"),
        ("t.shop.lock", "t.shop = Shop(Lock(True))", "unsupported"),
        ("s.lock", "again = s\n        again.lock = Lock(True)", "unsupported"),
        ("s.lock, s.lock", "pass", "unsupported"),
    ],
)
def test_with_something_in_a_field(what: str, body: str, result: str) -> None:
    assert one(LOCKS.replace("WHAT", what).replace("BODY", body)).status == result


def test_types_inside_are_looked_at() -> None:
    source = "def f() -> int:\n    ensures(lambda r: r == 1)\n    def g(x: int) -> WHAT:\n        return x\n    return 1\n"
    assert one(source.replace("WHAT", "int")).status == "verified"
    assert one(source.replace("WHAT", "Missing")).status == "unsupported"


def test_enter_that_returns_the_object() -> None:
    source = LOCKS.replace("-> None:\n        requires(not self.held)\n        modifies(self)\n        ensures(lambda: self.held)\n        self.held = True", "-> 'Lock':\n        requires(not self.held)\n        modifies(self)\n        ensures(lambda r: self.held)\n        self.held = True\n        return self")
    assert "return self\n" in source
    assert one(source.replace("WHAT", "s.lock").replace("BODY", "s.sold += 1")).status == "verified"
    assert one(source.replace("WHAT", "s.lock").replace("BODY", "return s.lock.held is False")).status != "verified"
    assert one(source.replace("WHAT", "s.lock as k").replace("BODY", "k.held = False")).status == "unsupported"
    assert one(source.replace("WHAT", "s.lock").replace("BODY", "pass\n    s.lock.__enter__()\n    s.lock.__exit__(None, None, None)")).status == "verified"
    r = one(LOCKS.replace("WHAT", "s.lock as k").replace("BODY", "pass"))
    assert r.status == "unsupported" and "returns nothing" in r.message
