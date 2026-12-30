"""Lists, dicts and sets inside others, which can be changed there. Names work as in test_verify."""

from test_verify import wrong

HEAD = "from pyproven import decreases, ensures, invariant, modifies, old, raises, requires\n"
MORE = """
def ok_push(xs: list[int], n: int) -> None:
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)) + 1)
    xs.append(n)
def ok_grow(g: list[list[int]]) -> int:
    requires(len(g) > 0)
    modifies(g)
    ensures(lambda r: len(g) == len(old(g)) and len(g[0]) == len(old(g)[0]) + 1)
    g[0].append(1)
    return 1
def ok_two(a: int, xs: list[int]) -> int:
    ensures(lambda r: r == len(xs))
    return len(xs)
"""


def bad(source: str) -> list[str]:
    return wrong(MORE + source, HEAD)


def test_changes_inside() -> None:
    assert bad("""
def ok_cell(g: list[list[int]], i: int, j: int, n: int) -> None:
    requires(0 <= i < len(g) and 0 <= j < len(g[i]))
    modifies(g)
    ensures(lambda: g[i][j] == n and len(g) == len(old(g)))
    ensures(lambda: all(len(g[k]) == len(old(g)[k]) for k in range(len(g))))
    ensures(lambda: all(k == i or g[k] == old(g)[k] for k in range(len(g))))
    g[i][j] = n
def bad_index_row(g: list[list[int]], n: int) -> None:
    modifies(g)
    g[0][0] = n
def bad_index_cell(g: list[list[int]], n: int) -> None:
    requires(len(g) > 0)
    modifies(g)
    g[0][0] = n
def bad_ensures_others(g: list[list[int]]) -> None:
    requires(len(g) > 1)
    modifies(g)
    ensures(lambda: g[0] == old(g)[0])
    g[0].append(1)
def no_modifies(g: list[list[int]]) -> None:
    requires(len(g) > 0)
    ensures(lambda: len(g) > 0)
    g[0].append(1)
def ok_dict(d: dict[str, list[int]], k: str, n: int) -> None:
    modifies(d)
    ensures(lambda: k in d and len(d[k]) >= 1 and d[k][-1] == n)
    if k not in d:
        d[k] = []
    d[k].append(n)
def ok_dict_of_dicts(d: dict[str, dict[str, int]]) -> None:
    requires("a" in d and "b" in d["a"])
    modifies(d)
    ensures(lambda: "b" not in d["a"] and d["a"]["c"] == 3 and len(d["a"]) >= 1)
    del d["a"]["b"]
    d["a"]["c"] = 2
    d["a"]["c"] += 1
def ok_three(g: list[list[list[int]]]) -> None:
    requires(len(g) == 1 and len(g[0]) == 1 and len(g[0][0]) == 0)
    modifies(g)
    ensures(lambda: g[0][0] == [5] and len(g[0]) == 1)
    g[0][0] += [5]
def ok_local(n: int) -> int:
    requires(n > 0)
    ensures(lambda r: r == 7)
    g = [[0, 0] for i in range(n)]
    g[n - 1][1] = 7
    return g[n - 1][1] + g[n - 1][0]
def ok_loop(g: list[list[int]]) -> None:
    modifies(g)
    ensures(lambda: all(len(g[i]) == len(old(g)[i]) + 1 for i in range(len(g))) and len(g) == len(old(g)))
    for i in range(len(g)):
        invariant(len(g) == len(old(g)) and all(len(g[k]) == len(old(g)[k]) + (1 if k < i else 0) for k in range(len(g))))
        g[i].append(0)
def ok_from_above(g: list[list[int]]) -> None:
    requires(len(g) == 2 and len(g[0]) == 1 and len(g[1]) == 1)
    modifies(g)
    ensures(lambda: g[1][0] == old(g)[0][0] + 1 and g[1][-1] == g[0][0])
    g[1][0] = g[0][0] + 1
    g[1].append(g[0][0])
def ok_handled(g: list[list[int]]) -> int:
    modifies(g)
    ensures(lambda r: r == (1 if len(old(g)) > 0 and len(old(g)[0]) > 0 else 0))
    try:
        g[0].pop()
    except IndexError:
        return 0
    return 1
def ok_calls(g: list[list[int]]) -> int:
    requires(len(g) == 1)
    modifies(g)
    ensures(lambda r: r == len(old(g)[0]) + 1)
    ok_grow(g)
    return len(g[0])
""") == []


def test_lists_that_are_in_use() -> None:
    """Each of these would see an old length."""
    assert bad("""
def no_argument(g: list[list[int]]) -> int:
    requires(len(g) > 0 and len(g[0]) > 0)
    modifies(g)
    ensures(lambda r: r == len(old(g)[0]))
    return ok_two(g[0].pop(), g[0]) if len(g) > 5 else len(g[0] + [g[0].pop()]) - 1
def no_sum(g: list[list[int]]) -> int:
    requires(len(g) > 0 and len(g[0]) > 0)
    modifies(g)
    ensures(lambda r: r == len(old(g)[0]) + 1)
    return len(g[0] + [g[0].pop()])
def no_call(g: list[list[int]]) -> int:
    requires(len(g) > 0)
    modifies(g)
    ensures(lambda r: r == len(old(g)[0]) + 1)
    return len(g[0] + [ok_grow(g)])
def no_return_in_loop(g: list[list[int]]) -> int:
    modifies(g)
    ensures(lambda r: len(old(g)) == 0 or r == len(old(g)[0]))
    for row in g:
        g[0].append(1)
        return len(row)
    return 0
def no_slice_in_loop(g: list[list[int]]) -> int:
    modifies(g)
    ensures(lambda r: len(old(g)) == 0 or r == len(old(g)[0]))
    for row in g[0:]:
        g[0].append(1)
        return len(row)
    return 0
def no_inner_loop(g: list[list[int]]) -> int:
    requires(len(g) > 0)
    modifies(g)
    ensures(lambda r: r == 0)
    for x in g[0]:
        g[0].append(x)
        return 0
    return 0
def no_values(d: dict[str, list[int]]) -> int:
    requires("a" in d)
    modifies(d)
    ensures(lambda r: r >= 0)
    for row in d.values():
        d["a"].append(1)
        return len(row)
    return 0
def no_finally(g: list[list[int]]) -> list[int]:
    requires(len(g) > 0)
    modifies(g)
    ensures(lambda r: r == old(g)[0])
    try:
        return g[0]
    finally:
        g[0].append(1)
def no_second_name(g: list[list[int]]) -> int:
    requires(len(g) > 0)
    modifies(g)
    ensures(lambda r: r == len(old(g)[0]))
    row = g[0]
    g[0].append(1)
    return len(row)
def no_same_twice(xs: list[int]) -> int:
    modifies(xs)
    ensures(lambda r: r == len(xs))
    g = [xs, xs]
    g[0].append(1)
    return len(g[1])
def no_shared_rows(n: int) -> int:
    ensures(lambda r: r == 0)
    row = [0]
    row.append(1)
    g = [row for i in range(2)]
    g[0][0] = 5
    return g[1][0]
def no_copy_of_outer(g: list[list[int]]) -> int:
    requires(len(g) > 0)
    modifies(g)
    ensures(lambda r: r == len(old(g)[0]))
    h = list(g)
    g[0].append(1)
    return len(h[0])
def no_while_place(g: list[list[int]]) -> None:
    requires(len(g) > 0)
    modifies(g)
    ensures(lambda: len(g) > 0)
    g[0][g[0].pop()] = 1
""") == []
