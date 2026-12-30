"""ok_ functions must be proved, bad_<kind>_ must fail with that kind of goal, and no_ must be refused."""

import time
from pathlib import Path

import pytest

from pyproven.cli import main
from pyproven.verify import check

HEAD = "from pyproven import decreases, ensures, invariant, requires\n"


def wrong(source: str, head: str = HEAD) -> list[str]:
    out = []
    for r in check(head + source):
        if r.name.startswith("ok_"):
            good = r.status == "verified"
        elif r.name.startswith("no_"):
            good = r.status == "unsupported"
        elif r.name.startswith("bad_"):
            good = r.status == "not proved" and r.failures[0].kind == r.name.split("_")[1]
        else:
            continue
        if not good:
            out.append(f"{r.name}: {r.status} {r.message} {[(f.kind, f.text) for f in r.failures]}")
    return out


def test_numbers() -> None:
    assert wrong("""
def ok_floor(a: int, b: int) -> int:
    requires(b != 0)
    ensures(lambda r: a == b * r + a % b)
    return a // b
def ok_negative() -> int:
    ensures(lambda r: r == -4)
    return 7 // -2
def ok_remainder() -> int:
    ensures(lambda r: r == -1)
    return 7 % -2
def ok_sign(a: int, b: int) -> int:
    requires(b < 0)
    ensures(lambda r: b < r <= 0)
    return a % b
def bad_ensures_sign(a: int, b: int) -> int:
    requires(b != 0)
    ensures(lambda r: r >= 0)
    return a % b
def bad_division(a: int, b: int) -> int:
    ensures(lambda r: r == a // b)
    return a // b
def ok_large(a: int) -> int:
    ensures(lambda r: r > a)
    return a + 1
def ok_chain(a: int) -> bool:
    ensures(lambda r: r == (a > 0 and a < 5))
    return 0 < a < 5
def no_mixed(a: int, b: bool) -> bool:
    ensures(lambda r: r)
    return a == b
def no_true_division(a: int) -> int:
    ensures(lambda r: r == a)
    return a / 1
def bad_ensures_truthy(a: int) -> bool:
    ensures(lambda r: r)
    return not a
""") == []


def test_lists() -> None:
    assert wrong("""
def ok_last(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda r: r == xs[len(xs) - 1])
    return xs[-1]
def bad_index(xs: list[int]) -> int:
    ensures(lambda r: r == r + 0 and len(xs) >= 0 and r == xs[0])
    return xs[0]
def bad_index_end(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda r: r > 0)
    return xs[len(xs)]
def bad_index_contract(xs: list[int]) -> int:
    ensures(lambda r: r == xs[5])
    return 0
def ok_guarded(xs: list[int]) -> bool:
    ensures(lambda r: not r or len(xs) > 0)
    return len(xs) > 0 and xs[0] == 1
def no_change(xs: list[int]) -> int:
    ensures(lambda r: r == 0)
    xs[0] = 1
    return 0
def no_append(xs: list[int]) -> int:
    ensures(lambda r: r == 0)
    xs.append(1)
    return 0
""") == []


def test_loops() -> None:
    assert wrong("""
def ok_count(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r == n)
    k = 0
    for i in range(n):
        invariant(k == i)
        k += 1
    return k
def bad_ensures_empty(n: int) -> int:
    ensures(lambda r: r == n)
    k = 0
    for i in range(n):
        invariant(k == i)
        k += 1
    return k
def bad_invariant(n: int) -> int:
    requires(n > 0)
    ensures(lambda r: r == n)
    k = 0
    for i in range(n):
        invariant(k == i and i < n)
        k += 1
    return k
def bad_ensures_forgotten(n: int) -> int:
    ensures(lambda r: r == 0)
    k = 0
    for i in range(n):
        k += 1
    return k
def bad_decreases(n: int) -> int:
    ensures(lambda r: r >= n)
    k = 0
    while k < n:
        decreases(n - k)
        k += 0
    return k
def bad_ensures_break(n: int) -> int:
    ensures(lambda r: r >= n)
    k = 0
    while k < n:
        decreases(n - k)
        k += 1
        if k == 3:
            break
    return k
def no_after(n: int) -> int:
    ensures(lambda r: r == n - 1)
    for i in range(n):
        pass
    return i
def ok_counter(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r == n)
    k = 0
    for i in range(n):
        invariant(k == i)
        i = 0
        k += 1
    return k
def bad_assert_counter(n: int) -> None:
    requires(n > 0)
    for i in range(n):
        i = 5
        assert i < n
def ok_nested(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r >= 0)
    k: int
    k = 0
    for _ in range(n):
        invariant(k >= 0)
        for _ in range(n):
            invariant(k >= 0)
            k += 1
    return k
""") == []


def test_calls() -> None:
    assert wrong("""
def ok_inc(n: int, by: int = 1) -> int:
    requires(by > 0)
    ensures(lambda r: r > n)
    return n + by
def ok_back(n: int, by: int = -1) -> int:
    ensures(lambda r: r == n + by)
    return n + by
def ok_use_back(n: int) -> int:
    ensures(lambda r: r == n - 1)
    return ok_back(n)
def ok_use(n: int) -> int:
    ensures(lambda r: r > n + 1)
    return ok_inc(n=ok_inc(n), by=2)
def bad_ensures_only_promise(n: int) -> int:
    ensures(lambda r: r == n + 1)
    return ok_inc(n)
def bad_requires(n: int) -> int:
    ensures(lambda r: r > n)
    return ok_inc(n, n)
def ok_short(n: int) -> bool:
    ensures(lambda r: r or n != 0)
    return n == 0 or ok_inc(1, abs(n)) > 1
def ok_sum(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: 2 * r == n * (n + 1))
    decreases(n)
    return 0 if n == 0 else n + ok_sum(n - 1)
def bad_decreases_forever(n: int) -> int:
    ensures(lambda r: r > 0)
    decreases(n)
    return bad_decreases_forever(n)
def ok_nothing(n: int) -> None:
    requires(n > 0)
    ensures(lambda: n >= 1)
    assert n > 0
def bad_return(n: int) -> int:
    ensures(lambda r: r == n)
    if n > 0:
        return n
def bad_assert(n: int) -> int:
    ensures(lambda r: r == n)
    assert n != 7
    return n
def ok_entry(n: int) -> int:
    ensures(lambda r: r == n + 1)
    n += 1
    return n
def bad_ensures_entry(n: int) -> int:
    ensures(lambda r: r == n)
    n += 1
    return n
""") == []


def test_promises_that_say_nothing() -> None:
    reports = check(HEAD + """
def a(n: int) -> int:
    requires(n > 0 and n < 0)
    ensures(lambda r: r == 1)
    return 2
def b(n: int) -> int:
    ensures(lambda r: r == r)
    return n
""")
    assert [r.failures[0].reason for r in reports] == ["contradiction", "trivial"]


def test_relying_on_what_is_not_proved() -> None:
    reports = {r.name: r for r in check(HEAD + """
def lie(n: int) -> int:
    ensures(lambda r: r == 5)
    return n
def user() -> int:
    ensures(lambda r: r == 5)
    return lie(1)
def far() -> int:
    ensures(lambda r: r == 5)
    return user()
def even(n: int) -> bool:
    ensures(lambda r: r)
    return odd(n)
def odd(n: int) -> bool:
    ensures(lambda r: r)
    return even(n)
""")}
    assert [reports[n].status for n in ("lie", "user", "far", "even")] == ["not proved", "conditional", "conditional", "verified"]
    assert not reports["even"].terminates


@pytest.mark.parametrize("extra", [
    "def len(xs): return 7", "len = lambda xs: 7", "import other as len", "for len in [1]: pass", "from other import *",
    "def change():\n    global len\n    len = None", "requires = print", "def ok_size(xs): return 1", "class int: pass",
])
def test_names_with_another_meaning(extra: str) -> None:
    source = "def ok_size(xs: list[int]) -> int:\n    requires(True)\n    ensures(lambda r: r == len(xs))\n    return len(xs)\n"
    assert wrong(source) == []
    for text in (extra + "\n" + source, source + extra + "\n"):
        assert all(r.status == "unsupported" for r in check(HEAD + text)), extra


def test_refused_places() -> None:
    assert wrong("""
class C:
    def no_method(self, n: int) -> int:
        ensures(lambda r: r == n)
        return n
async def no_async(n: list[int]) -> list[int]:
    ensures(lambda r: r == n)
    return n
@cache
def no_decorated(n: int) -> int:
    ensures(lambda r: r == n)
    return n
def no_local_len(xs: list[int], len: int) -> int:
    ensures(lambda r: r == len(xs))
    return 0
def no_late(n: int) -> int:
    n += 1
    ensures(lambda r: r == n)
    return n
def no_unsure(c: bool) -> int:
    ensures(lambda r: r == 1)
    if c:
        x = 1
    return x
def no_generator(n: int) -> int:
    ensures(lambda r: r == n)
    yield 1
    return n
def no_walrus(n: int) -> int:
    ensures(lambda r: r == n)
    return (m := n)
def no_call_in_all(n: int) -> bool:
    ensures(lambda r: r)
    return all(ok_id(i) == i for i in range(n))
def ok_id(n: int) -> int:
    ensures(lambda r: r == n)
    return n
""") == []


@pytest.mark.parametrize("line", ["import pyproven", "import pyproven as p", "from pyproven import ensures as e", "from pyproven import *"])
def test_imports_that_would_hide_contracts(line: str) -> None:
    with pytest.raises(ValueError, match="import contracts by name"):
        check(line)


def test_names_inside_all_and_any() -> None:
    assert wrong("""
def no_later_name(n: int) -> None:
    requires(n == 1)
    assert all(i + j + n >= 0 for i in range(3) for j in range(n) for n in range(2))
def no_later_name_in_if(n: int) -> None:
    requires(n == 3)
    assert all(i >= 0 for i in range(3) if i < n for n in range(2))
def no_twice(n: int) -> None:
    requires(n == 3)
    assert all(i >= 0 for i in range(3) for i in range(2))
def ok_own_range(n: int) -> None:
    requires(n > 0)
    assert all(n < 5 for n in range(5)) and n > 0
def bad_assert_own_range(n: int) -> None:
    requires(n > 9)
    assert all(n > 9 for n in range(5))
def no_shadowed(xs: list[int]) -> None:
    requires(len(xs) > 0)
    assert all(len(xs) > 0 for len in range(3))
def no_shadowed_result(xs: list[int]) -> int:
    ensures(lambda len: len >= len(xs) - len(xs))
    return 0
def ok_same_name(xs: list[int]) -> int:
    ensures(lambda r: r == 0)
    for i in range(3):
        invariant(all(i >= 0 for i in range(2)))
    return 0
""") == []


def test_counters_used_again() -> None:
    assert wrong("""
def ok_reused(n: int) -> int:
    ensures(lambda r: r >= n)
    i, k = 0, 0
    while k < n:
        decreases(n - k)
        for i in range(3):
            pass
        k += 1
    return k
def bad_assert_reused(n: int) -> None:
    requires(n > 0)
    i = 7
    for i in range(n):
        pass
    assert i == 7
def no_other_type(n: int) -> None:
    requires(n > 0)
    i = True
    for k in range(n):
        for i in range(3):
            pass
""") == []


def test_code_that_is_never_reached() -> None:
    assert wrong("""
def no_yield(x: int) -> int:
    ensures(lambda r: r == x)
    return x
    yield
def no_global(x: int) -> int:
    ensures(lambda r: r == x)
    return x
    global y
def no_late_local(xs: list[int]) -> int:
    ensures(lambda r: r == 0)
    return len(xs) - len(xs)
    len = 3
""") == []


@pytest.mark.parametrize("extra", [
    "def h(a=(len := 5)): pass", "@d(len := 3)\ndef h(): pass", "k = lambda a=(len := 3): a", "class K((len := object)): pass",
    "ok_size.__defaults__ = (5,)", "ok_size.__code__ = other.__code__", 'globals()["len"] = 1', "import builtins", "from builtins import setattr",
    'setattr(ok_size, "__code__", 1)', 'exec("len = 1")', "[(len := x) for x in y]",
])
def test_hidden_changes(extra: str) -> None:
    source = "def ok_size(xs: list[int]) -> int:\n    requires(True)\n    ensures(lambda r: r == len(xs))\n    return len(xs)\n"
    assert all(r.status == "unsupported" for r in check(HEAD + source + extra + "\n")), extra


def test_nothing_is_left_out() -> None:
    reports = check(HEAD + """
class A:
    def f(self, x: int) -> int:
        ensures(lambda r: r > x)
        return x
    def g(self, x: int) -> int:
        ensures(lambda r: r > x)
        return x
def f(x: int) -> int:
    ensures(lambda r: r == x)
    return x
""")
    assert [(r.name, r.status) for r in reports] == [("f", "unsupported"), ("g", "unsupported"), ("f", "verified")]
    for text in ("try:\n    from pyproven import ensures\nexcept ImportError: pass", "def f(x: int) -> int:\n    from pyproven import ensures\n    return x"):
        with pytest.raises(ValueError, match="import contracts by name"):
            check(text)


def test_files_are_read_as_python_reads_them() -> None:
    body = HEAD + "def f(x: int) -> int:\n    ensures(lambda r: r == x)\n    # \\u000a    return 0\n    return x\n"
    assert check(("# coding: raw_unicode_escape\n" + body).encode())[0].status == "not proved"
    assert check(b"\xef\xbb\xbf" + body.encode())[0].status == "verified"
    with pytest.raises(ValueError, match="too deeply nested"):
        check(HEAD + "def f(x: int) -> int:\n    ensures(lambda r: r == x)\n    return x" + " + 0" * 5000)


def test_counterexamples_are_short() -> None:
    f = check(HEAD + "def f(a: list[int], n: int) -> None:\n    requires(n >= 0 and len(a) > 2)\n    assert a[2] > 100\n")[0].failures[0]
    assert f.example["a"].count(",") in (2, 3) and "…" not in f.example["a"]


def test_contracts_that_would_go_unnoticed() -> None:
    assert wrong("""
def no_dead_promise(n: int) -> int:
    requires(n > 0)
    return n
    ensures(lambda r: r > n)
def no_dead_invariant(n: int) -> int:
    requires(n > 0)
    for i in range(n):
        continue
        invariant(False)
    return n
def no_nested_contract(n: int) -> int:
    requires(n > 0)
    if n > 1:
        requires(n > 2)
    return n
""") == []
    source = "def ok(n: int) -> int:\n    requires(n > 0)\n    return n\ndef bad(n: int) -> int:\n    ensures(lambda r: r > n)\n    return n\n"
    assert [r.status for r in check("from pyproven import requires\nfrom mine import ensures\n" + source)] == ["verified", "unsupported"]
    with pytest.raises(ValueError, match="import contracts by name"):
        check("from pyproven import requires\nfrom pyproven.__init__ import ensures\n" + source)


def test_many_calls_do_not_take_forever() -> None:
    first = "".join(f"def f{i}(n: int) -> int:\n    ensures(lambda r: r == 0)\n    return 0\n" for i in range(3))
    rest = "".join(f"def f{i}(n: int) -> int:\n    ensures(lambda r: r == 0)\n    return f{i - 1}(n) + f{i - 2}(n) + f{i - 3}(n)\n" for i in range(3, 60))
    start = time.monotonic()
    assert all(r.status == "verified" and r.terminates for r in check(HEAD + first + rest))
    assert time.monotonic() - start < 20


def test_examples_and_command_line(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    assert main(["check", str(Path(__file__).parent.parent / "examples")]) == 0
    assert "16 verified" in capsys.readouterr().out
    bad = tmp_path / "bad.py"
    bad.write_text(HEAD + "def f(n: int) -> int:\n    ensures(lambda r: r > n)\n    return n\n")
    assert main(["check", str(bad)]) == 1
    assert "counterexample: n = 0, result = 0" in capsys.readouterr().out
    bad.write_text("def f(:")
    assert main(["check", str(bad)]) == 1
    bad.write_text("x = 1")
    assert main(["check", str(bad)]) == 1
