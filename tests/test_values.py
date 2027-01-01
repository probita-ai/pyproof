"""Texts, floats, lists that change, dicts, sets, None, tuples, dataclasses and errors. Names work as in test_verify."""

from pathlib import Path

from test_verify import wrong

from pyproven.verify import check

HEAD = "from dataclasses import dataclass\nfrom pyproven import decreases, ensures, invariant, modifies, old, raises, requires\n"
STD = Path(__file__).parent.parent / "src" / "pyproven" / "std"


def bad(source: str) -> list[str]:
    return wrong(source, HEAD)


def test_texts() -> None:
    assert bad("""
def ok_join(a: str, b: str) -> str:
    ensures(lambda r: len(r) == len(a) + len(b) and r.startswith(a) and r.endswith(b))
    return f"{a}{b}"
def ok_item(s: str) -> str:
    requires(s != "")
    ensures(lambda r: len(r) == 1 and r in s and s.endswith(r))
    return s[-1]
def ok_slice(s: str) -> str:
    ensures(lambda r: len(r) <= 3 and s.startswith(r))
    return s[:3]
def ok_number() -> str:
    ensures(lambda r: r == "-12 True")
    return f"{-12} {True}"
def ok_escape() -> str:
    ensures(lambda r: len(r) == 8)
    return "\\\\u{61}\\u00e9x"
def bad_index_empty(s: str) -> str:
    ensures(lambda r: len(r) == 1)
    return s[0]
def bad_ensures_case(s: str) -> str:
    ensures(lambda r: r == s)
    return s + "" if s != "" else "x"
def no_order(a: str, b: str) -> str:
    ensures(lambda r: r == a)
    return max(a, b)
def no_upper(a: str) -> str:
    ensures(lambda r: r == a)
    return a.upper()
""") == []


def test_floats() -> None:
    assert bad("""
def ok_half(x: float) -> float:
    requires(0.0 <= x <= 1.0)
    ensures(lambda r: 0.0 <= r <= x)
    return x / 2
def ok_tenths() -> bool:
    ensures(lambda r: not r)
    return 0.1 + 0.2 == 0.3
def bad_ensures_nan(x: float) -> float:
    ensures(lambda r: r == x)
    return x
def bad_ensures_order(a: float, b: float, c: float) -> bool:
    ensures(lambda r: r)
    return (a + b) + c == a + (b + c)
def bad_division_zero(a: float, b: float) -> float:
    requires(b >= 0.0)
    ensures(lambda r: r == a or r != a and b < 9.0)
    return a / b
def no_mixed(x: float, n: int) -> float:
    ensures(lambda r: r > x)
    return x + n
def no_int_for_float() -> float:
    ensures(lambda r: r == 1.0)
    return 1
""") == []


def test_lists_that_change() -> None:
    assert bad("""
def ok_swap(xs: list[int], i: int, j: int) -> None:
    requires(0 <= i < len(xs) and 0 <= j < len(xs))
    modifies(xs)
    ensures(lambda: xs[i] == old(xs)[j] and xs[j] == old(xs)[i] and len(xs) == len(old(xs)))
    xs[i], xs[j] = xs[j], xs[i]
def ok_caller() -> int:
    ensures(lambda r: r == 2)
    a = [1, 2]
    ok_swap(a, 0, 1)
    return a[0]
def ok_second_name() -> int:
    ensures(lambda r: r == 3)
    a = [1, 2]
    b = a
    b.append(5)
    return len(a)
def ok_copy() -> int:
    ensures(lambda r: r == 2)
    a = [1, 2]
    b = list(a)
    b.append(5)
    return len(a)
def ok_build(n: int) -> list[int]:
    requires(n >= 0)
    ensures(lambda r: len(r) == n and all(r[i] == i * i for i in range(n)))
    out = []
    for i in range(n):
        invariant(len(out) == i and all(out[j] == j * j for j in range(i)))
        out.append(i * i)
    return out
def ok_pop(xs: list[int]) -> int:
    requires(len(xs) > 0)
    modifies(xs)
    ensures(lambda r: r == old(xs)[-1] and len(xs) == len(old(xs)) - 1)
    return xs.pop()
def ok_slice_after_pop(xs: list[int]) -> list[int]:
    requires(len(xs) == 3 and xs[2] == -1)
    modifies(xs)
    ensures(lambda r: len(r) == 1)
    return xs[xs.pop():]
def bad_index_empty(xs: list[int]) -> int:
    modifies(xs)
    ensures(lambda r: r == old(xs)[-1] or len(old(xs)) == 0)
    return xs.pop()
def bad_assert_second_name(n: int) -> None:
    requires(n > 0)
    a = [1, 2]
    b = a
    b[0] = 9
    assert a[0] == 1
def bad_ensures_after_loop(n: int) -> int:
    requires(n > 3)
    ensures(lambda r: r == 0)
    xs: list[int] = []
    for i in range(n):
        for j in range(2):
            xs.append(i)
    return len(xs)
def no_modifies(xs: list[int]) -> None:
    ensures(lambda: len(xs) > 0)
    xs.append(1)
def no_same_twice() -> int:
    ensures(lambda r: r == 0)
    a = [1, 2]
    ok_two(a, a)
    return a[0]
def ok_two(xs: list[int], ys: list[int]) -> None:
    modifies(xs)
    ensures(lambda: len(xs) == 0 and len(ys) == len(old(ys)))
    xs.clear()
def ok_itself(xs: list[int]) -> list[int]:
    ensures(lambda r: r == xs)
    return xs
def no_borrowed(xs: list[int]) -> int:
    requires(len(xs) == 1)
    ensures(lambda r: r == 1)
    ys = ok_itself(xs)
    ys.append(1)
    return len(xs)
def no_shared_row() -> list[list[int]]:
    ensures(lambda r: r[0][0] == 0)
    row = [0]
    grid = [row, row]
    row[0] = 1
    return grid
def no_change_in_return(xs: list[int]) -> tuple[list[int], int]:
    requires(len(xs) == 1)
    modifies(xs)
    ensures(lambda r: len(r[0]) == 1)
    return xs, xs.pop()
def no_change_while_going_through(xs: list[int]) -> None:
    modifies(xs)
    ensures(lambda: len(xs) >= 0 and len(old(xs)) == 1)
    for x in xs:
        xs.append(x)
def no_second_name_in_loop(n: int) -> int:
    requires(n > 3)
    ensures(lambda r: r == 0)
    xs: list[int] = []
    ys = xs
    for i in range(n):
        ys.append(i)
        ys = [1]
    return len(xs)
""") == []


def test_dicts_and_sets() -> None:
    assert bad("""
def ok_get(d: dict[str, int], k: str) -> int:
    ensures(lambda r: (k in d and r == d[k]) or (k not in d and r == 0))
    return d.get(k, 0)
def ok_put(d: dict[str, int], k: str) -> None:
    modifies(d)
    ensures(lambda: d[k] == 1 and all(j == k or d[j] == old(d)[j] for j in d) and len(d) >= len(old(d)))
    d[k] = 1
def ok_set(s: set[int]) -> int:
    ensures(lambda r: r >= 1)
    t = set(s)
    t.add(4)
    return len(t)
def ok_same_order() -> bool:
    ensures(lambda r: r)
    return {"a": 1, "b": 2} == {"b": 2, "a": 1} and {1, 2, 2} == {2, 1}
def bad_key_missing(d: dict[str, int], k: str) -> int:
    ensures(lambda r: r == d[k] or k not in d)
    return d[k]
def bad_ensures_size(s: set[int], x: int) -> None:
    modifies(s)
    ensures(lambda: len(s) == len(old(s)) + 1)
    s.add(x)
def bad_ensures_first(d: dict[str, int]) -> int:
    ensures(lambda r: r == 0)
    for k in d:
        return d[k]
    return 0
""") == []


def test_none_tuples_and_dataclasses() -> None:
    assert bad("""
@dataclass(frozen=True)
class P:
    x: int
    y: int = 0
@dataclass
class Q:
    x: int
def ok_find(xs: list[int], x: int) -> int | None:
    ensures(lambda r: r is None or xs[r] == x)
    for i, y in enumerate(xs):
        if y == x:
            return i
    return None
def ok_use(xs: list[int]) -> int:
    ensures(lambda r: r == -1 or xs[r] == 3)
    i = ok_find(xs, 3)
    return -1 if i is None else i
def ok_divide(a: int, b: int) -> tuple[int, int]:
    requires(b > 0)
    ensures(lambda r: a == r[0] * b + r[1] and 0 <= r[1] < b)
    return a // b, a % b
def ok_take_apart() -> int:
    ensures(lambda r: r == 4)
    q, m = ok_divide(9, 2)
    return 4 if q * 2 + m == 9 else 0
def ok_point(p: P) -> P:
    ensures(lambda r: r.x == p.x + 1 and r.y == 0 and r == P(p.x + 1))
    return P(x=p.x + 1)
def bad_none_unchecked(n: int | None) -> int:
    ensures(lambda r: n is not None and r == n + 1)
    return n + 1
def ok_class_that_can_change(q: Q) -> int:
    ensures(lambda r: r == q.x)
    return q.x
""") == []


def test_errors() -> None:
    assert bad("""
def ok_root(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    if n < 0:
        raise ValueError("negative")
    return n
def bad_raises_too_often(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    if n <= 0:
        raise ValueError
    return n
def bad_raises_not_often_enough(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    return n
def bad_raises_caller(n: int) -> int:
    ensures(lambda r: r == n)
    return ok_root(n)
def no_unsaid(n: int) -> int:
    ensures(lambda r: r == n)
    if n < 0:
        raise ValueError
    return n
def ok_try(n: int) -> int:
    ensures(lambda r: r == n)
    try:
        return n
    except ValueError:
        return 0
""") == []


def test_library() -> None:
    found = [r for f in sorted(STD.glob("*.py")) for r in check(f.read_bytes(), 5000)]
    assert len(found) >= 45
    assert [r.name for r in found if r.status != "verified" or not r.terminates] == []
    assert bad("""
from pyproven.std.lists import index_of, swap
def ok_use(xs: list[int]) -> bool:
    ensures(lambda r: r == (3 in xs))
    return index_of(xs, 3) is not None
def bad_requires_empty(xs: list[int]) -> None:
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)))
    swap(xs, 0, 0)
""") == []


def test_one_list_with_two_names() -> None:
    assert bad("""
def no_kept_argument(m: list[list[int]], a: list[int]) -> None:
    modifies(m)
    ensures(lambda: len(m) == old(len(m)) + 1)
    return m.append(a)
def no_optional_grows(o: list[int] | None) -> None:
    requires(o is not None)
    ensures(lambda: 1 == 1)
    o += [1]
def ok_make() -> tuple[list[int], list[int]]:
    ensures(lambda r: len(r[0]) == 0 and len(r[1]) == 0)
    x: list[int] = []
    y: list[int] = []
    return (x, y)
def ok_use_both() -> int:
    ensures(lambda r: r == 0)
    p, q = ok_make()
    p.append(1)
    return len(q)
def ok_pick(t: tuple[list[int], list[int]], c: bool) -> tuple[list[int], list[int]]:
    ensures(lambda r: c or len(r[1]) == 0)
    a: list[int] = []
    b: list[int] = []
    return t if c else (a, b)
def no_picked() -> int:
    ensures(lambda r: r == 0)
    t = ok_make()
    p, q = ok_pick(t, True)
    p.append(1)
    return len(t[0])
def ok_loop() -> tuple[list[int], list[int]]:
    ensures(lambda r: len(r[0]) == 0 and len(r[1]) == 0)
    a: list[int] = []
    b: list[int] = []
    for i in range(1):
        invariant(len(b) == 0)
        b = a
    return (a, b)
def no_looped() -> int:
    ensures(lambda r: r == 0)
    p, q = ok_loop()
    p.append(1)
    return len(q)
def ok_optional(xs: list[int], o: list[int] | None) -> int:
    modifies(xs)
    requires(len(xs) == 1 and o is not None and o == [7])
    ensures(lambda r: r == 7)
    xs[0] = 0
    return 7 if o is None else o[0]
def no_given_twice() -> int:
    ensures(lambda r: r == 7)
    a = [7]
    return ok_optional(a, a)
def ok_given_once() -> int:
    ensures(lambda r: r == 7)
    a, b = [7], [7]
    return ok_optional(a, b)
def ok_new_each_round(n: int) -> list[int]:
    requires(n > 0)
    ensures(lambda r: len(r) <= 1)
    last: list[int] = []
    for i in range(n):
        invariant(len(last) <= 1)
        tmp: list[int] = []
        tmp.append(i)
        last = tmp
    return last
""") == []


def test_loops_that_mislead() -> None:
    assert bad("""
def no_condition_that_changes() -> None:
    ensures(lambda: 1 == 1)
    xs: list[int] = []
    while xs.append(0) is None:
        decreases(len(xs))
        xs.pop()
def no_counter_of_another_type() -> int:
    requires(True)
    i = 0
    for i in range(3):
        i = "a"
    return i + 1
def ok_last_number(n: int) -> int:
    requires(n > 0)
    ensures(lambda r: r == n - 1)
    i = 7
    for i in range(n):
        pass
    return i
def ok_no_round() -> int:
    ensures(lambda r: r == 7)
    i = 7
    for i in range(0):
        pass
    return i
def ok_break(n: int) -> int:
    requires(n > 5)
    ensures(lambda r: r == 3)
    i = 7
    for i in range(n):
        invariant(i <= 3)
        if i == 3:
            break
    return i
def ok_length(o: list[int] | None) -> int:
    ensures(lambda r: r >= 0)
    if o is None:
        return 0
    return len(o)
""") == []


def test_what_counts_as_true() -> None:
    assert bad("""
def ok_not_empty(xs: list[int], s: str, n: int, o: int | None) -> int:
    ensures(lambda r: r == 0 or (len(xs) > 0 and s != "" and n != 0 and o is not None and o != 0))
    if xs and s and n and o:
        return 1
    return 0
def ok_square(n: int) -> int:
    ensures(lambda r: r >= 0 and r == n * n)
    return n ** 2
def no_or_as_a_value(n: int) -> bool:
    ensures(lambda r: r)
    return n or True
def no_whole_or_float(c: bool, y: float) -> bool:
    requires(c)
    ensures(lambda r: r)
    a = 9007199254740992 if c else y
    b = 1 if c else y
    return a + b == a
def bad_raises_which(n: int) -> int:
    raises(ValueError, n < 0)
    raises(TypeError, n < 0)
    ensures(lambda r: r == n)
    if n < 0:
        raise TypeError
    return n
@dataclass(frozen=True)
class P:
    x: int
    def twice(self) -> int:
        return self.x * 2
def ok_method_unused(p: P) -> int:
    ensures(lambda r: r == p.x)
    return p.x
def no_method(p: P) -> int:
    ensures(lambda r: r == 2 * p.x)
    return p.twice()
""") == []
    assert bad("""
@dataclass(frozen=True)
class P:
    x: int
P.__eq__ = lambda a, b: False
def no_patched(a: int) -> bool:
    ensures(lambda r: r)
    return P(a) == P(a)
""") == []


def test_hidden_changes() -> None:
    p = "@dataclass(frozen=True)\nclass P:\n    x: int = 0\n"
    f = "def no_f() -> int:\n    ensures(lambda r: r == 0)\n    return P(0).x\n"
    assert bad(p + f.replace("no_f", "ok_f")) == []
    assert bad(p + "    def m(self, a: int = (x := 5)) -> int:\n        return a\n" + f) == []
    assert bad(p + "Q = P\nQ.__init__ = lambda self, x: None\n" + f) == []
    assert bad(p + "Q = P\nsetattr(Q, '__init__', None)\n" + f) == []
    assert bad("import sys\nsys.modules[__name__].abs = lambda n: 1\ndef no_f() -> int:\n    ensures(lambda r: r == 0)\n    return abs(0)\n") == []
    assert bad("def no_f(x: int = None) -> int:\n    ensures(lambda r: r == x + 1)\n    return x + 1\n") == []
    assert bad("def ok_f(x: int | None = None, y: int = -1) -> int:\n    ensures(lambda r: r == y)\n    return y\n") == []


def test_changes_within_one_expression() -> None:
    assert bad("""
def ok_same(a: list[int]) -> list[int]:
    ensures(lambda r: r == a)
    return a
def ok_clear(a: list[int]) -> int:
    modifies(a)
    ensures(lambda r: r == 0 and len(a) == 0)
    a.clear()
    return 0
def no_index(xs: list[int]) -> int:
    requires(len(xs) == 1 and xs[0] == 0)
    modifies(xs)
    ensures(lambda r: r == 0)
    return ok_same(xs)[xs.pop()]
def no_tuple(xs: list[int]) -> tuple[list[int], int]:
    requires(len(xs) == 1)
    modifies(xs)
    ensures(lambda r: len(r[0]) == 1)
    return (ok_same(xs), xs.pop())
def no_plus(xs: list[int]) -> list[int]:
    requires(len(xs) == 1)
    modifies(xs)
    ensures(lambda r: len(r) == 2)
    return ok_same(xs) + [xs.pop()]
def no_local() -> tuple[list[int], int]:
    ensures(lambda r: len(r[0]) == 1)
    x = [1]
    return (ok_same(x), ok_clear(x))
def ok_lent(xs: list[int]) -> tuple[list[int], int]:
    modifies(xs)
    ensures(lambda r: r[0] == xs and r[1] == len(xs))
    xs.append(1)
    return (ok_same(xs), len(xs))
def bad_index_invariant(xs: list[int]) -> None:
    requires(len(xs) == 1 and xs[0] == 5)
    modifies(xs)
    while xs.pop() > 0:
        invariant(len(xs) > 0 and xs[0] >= 0)
        invariant(xs[0] >= 0)
        xs.append(0)
def ok_invariant(xs: list[int]) -> None:
    requires(len(xs) > 0 and xs[0] == 0)
    modifies(xs)
    while xs.pop() > 0:
        invariant(len(xs) > 0 and xs[0] == 0)
""") == []


def test_none_as_a_key_and_asserts() -> None:
    assert bad("""
def ok_none(x: int | None, s: set[int]) -> bool:
    ensures(lambda r: r == (x is not None and x in s))
    return x in s
def no_assert_that_changes(xs: list[int]) -> None:
    requires(len(xs) == 1)
    modifies(xs)
    ensures(lambda: len(xs) == 0)
    assert xs.pop() < 1 or True
""") == []


def test_going_through_dicts_and_passing_errors_on() -> None:
    assert bad("""
def ok_total(d: dict[str, int]) -> int:
    requires(all(d[k] >= 0 for k in d))
    ensures(lambda r: r >= 0)
    t = 0
    for k, v in d.items():
        invariant(t >= 0)
        t += v
    return t
def ok_find(d: dict[str, int], x: int) -> str | None:
    ensures(lambda r: r is None or (r in d and d[r] == x))
    for k in d:
        if d[k] == x:
            return k
    return None
def ok_all_seen(d: dict[str, int]) -> bool:
    ensures(lambda r: r == all(d[k] > 0 for k in d))
    keys = list(d)
    for i in range(len(keys)):
        invariant(all(d[keys[j]] > 0 for j in range(i)))
        if d[keys[i]] <= 0:
            return False
    return True
def ok_values(d: dict[int, int]) -> list[int]:
    ensures(lambda r: len(r) == len(d))
    return [v + 1 for v in d.values()]
def ok_set(s: set[int]) -> list[int]:
    ensures(lambda r: len(r) == len(s) and all(x in s for x in r) and all(x in r for x in s))
    return list(s)
def bad_ensures_order(d: dict[int, int]) -> int:
    requires(1 in d and 2 in d and len(d) == 2)
    ensures(lambda r: r == 1)
    for k in d:
        return k
    return 1
def no_change(d: dict[int, int]) -> None:
    modifies(d)
    ensures(lambda: len(d) == len(old(d)))
    for k in d:
        d.pop(k)
def no_order_in_contract(d: dict[int, int]) -> int:
    ensures(lambda r: r == list(d)[0])
    return 0
def ok_root(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    if n < 0:
        raise ValueError
    return n
def ok_passes(a: int, b: int) -> int:
    raises(ValueError, a < 0 or b < 0)
    ensures(lambda r: r == a + b)
    return ok_root(a) + ok_root(b)
def bad_raises_less(a: int, b: int) -> int:
    raises(ValueError, a < 0)
    ensures(lambda r: r == a + b)
    return ok_root(a) + ok_root(b)
def bad_raises_more(a: int) -> int:
    raises(ValueError, a < 5)
    ensures(lambda r: r == a)
    return ok_root(a)
def bad_raises_other(a: int) -> int:
    raises(ValueError, a < 0)
    raises(TypeError, a < -3)
    ensures(lambda r: r == a)
    return ok_root(a)
def ok_in_loop(xs: list[int]) -> int:
    raises(ValueError, any(x < 0 for x in xs))
    ensures(lambda r: r >= 0)
    t = 0
    for i, x in enumerate(xs):
        invariant(t >= 0 and all(xs[j] >= 0 for j in range(i)))
        t += ok_root(x)
    return t
def ok_short(a: int, c: bool) -> bool:
    raises(ValueError, c and a < 0)
    ensures(lambda r: r == (c and a > 3))
    return c and ok_root(a) > 3
""") == []


def test_errors_that_never_come() -> None:
    assert bad("""
def bad_decreases_forever(n: int) -> int:
    decreases(n)
    raises(ValueError, n < 0)
    ensures(lambda r: r == 0)
    if n == 0:
        return 0
    return bad_decreases_forever(n - 1)
def ok_count_down(n: int) -> int:
    decreases(n)
    raises(ValueError, n < 0)
    ensures(lambda r: r == 0)
    if n < 0:
        raise ValueError
    return 0 if n == 0 else ok_count_down(n - 1)
def ok_small(n: int) -> int:
    raises(ValueError, n > 5)
    ensures(lambda r: r == n)
    if n > 5:
        raise ValueError
    return n
def no_error_in_assert(n: int) -> int:
    raises(ValueError, n > 5)
    ensures(lambda r: r == n and r <= 5)
    assert ok_small(n) == n
    return n
def ok_safe_in_assert(n: int) -> int:
    requires(n < 5)
    ensures(lambda r: r == n)
    assert ok_small(n) == n
    return n
""") == []


def test_old_in_an_invariant_is_the_current_value_when_the_program_runs() -> None:
    assert bad("""
def bad_index_of_old(xs: list[int]) -> int:
    requires(len(xs) == 1)
    modifies(xs)
    ensures(lambda r: r == 0)
    xs.pop()
    for i in range(1):
        invariant(old(xs)[0] == old(xs)[0])
    return 0
def bad_index_skipped(xs: list[int]) -> int:
    requires(len(xs) == 1)
    modifies(xs)
    ensures(lambda r: r == 0)
    xs.pop()
    for i in range(1):
        invariant(len(old(xs)) > len(xs) or xs[0] == 0)
    return 0
def bad_index_condition(xs: list[int]) -> int:
    requires(len(xs) == 1)
    modifies(xs)
    ensures(lambda r: r == 0)
    while xs.pop() > 0:
        invariant(len(xs) == 1)
        invariant(old(xs)[0] == old(xs)[0])
        xs.append(0)
    return 0
def no_old_in_decreases(xs: list[int]) -> int:
    requires(len(xs) == 1)
    modifies(xs)
    ensures(lambda r: r == 0)
    xs.pop()
    i = 1
    while i > 0:
        invariant(0 <= i <= 1)
        decreases(i + old(xs)[0] - old(xs)[0])
        i -= 1
    return 0
def ok_old_length(xs: list[int]) -> None:
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)) and all(x == 0 for x in xs))
    for i in range(len(xs)):
        invariant(len(xs) == len(old(xs)) and all(xs[j] == 0 for j in range(i)))
        invariant(all(xs[j] == old(xs)[j] for j in range(i, len(xs))))
        xs[i] = 0
""") == []
