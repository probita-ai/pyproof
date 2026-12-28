"""Proved functions on lists. Those that change a list say so with `modifies`; all others return a new list."""

from pyproven import decreases, ensures, invariant, modifies, old, requires


def index_of(xs: list[int], x: int) -> int | None:
    """The first place of x."""
    ensures(lambda r: (r is None and x not in xs) or (r is not None and 0 <= r < len(xs) and xs[r] == x and all(xs[i] != x for i in range(r))))
    for i in range(len(xs)):
        invariant(all(xs[j] != x for j in range(i)))
        if xs[i] == x:
            return i
    return None


def last_index_of(xs: list[int], x: int) -> int | None:
    """The last place of x."""
    ensures(lambda r: (r is None and x not in xs) or (r is not None and 0 <= r < len(xs) and xs[r] == x and all(xs[i] != x for i in range(r + 1, len(xs)))))
    i = len(xs)
    while i > 0:
        invariant(0 <= i <= len(xs) and all(xs[j] != x for j in range(i, len(xs))))
        decreases(i)
        i -= 1
        if xs[i] == x:
            return i
    return None


def index_of_text(xs: list[str], x: str) -> int | None:
    """The first place of a text."""
    ensures(lambda r: (r is None and x not in xs) or (r is not None and 0 <= r < len(xs) and xs[r] == x and all(xs[i] != x for i in range(r))))
    for i in range(len(xs)):
        invariant(all(xs[j] != x for j in range(i)))
        if xs[i] == x:
            return i
    return None


def is_sorted(xs: list[int]) -> bool:
    """Whether no item is less than the one before it."""
    ensures(lambda r: r == all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1)))
    for i in range(1, len(xs)):
        invariant(all(xs[j] <= xs[j + 1] for j in range(i - 1)))
        if xs[i - 1] > xs[i]:
            return False
    return True


def binary_search(xs: list[int], x: int) -> int | None:
    """A place of x in a sorted list, found by halving."""
    requires(all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs))))
    ensures(lambda r: (r is None and x not in xs) or (r is not None and 0 <= r < len(xs) and xs[r] == x))
    low, high = 0, len(xs)
    while low < high:
        invariant(0 <= low <= high <= len(xs))
        invariant(all(xs[i] < x for i in range(low)) and all(xs[i] > x for i in range(high, len(xs))))
        decreases(high - low)
        middle = (low + high) // 2
        if xs[middle] == x:
            return middle
        if xs[middle] < x:
            low = middle + 1
        else:
            high = middle
    return None


def maximum(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda r: r in xs and all(x <= r for x in xs))
    best = xs[0]
    for i in range(1, len(xs)):
        invariant(any(xs[j] == best for j in range(i)) and all(xs[j] <= best for j in range(i)))
        if xs[i] > best:
            best = xs[i]
    return best


def minimum(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda r: r in xs and all(x >= r for x in xs))
    best = xs[0]
    for i in range(1, len(xs)):
        invariant(any(xs[j] == best for j in range(i)) and all(xs[j] >= best for j in range(i)))
        if xs[i] < best:
            best = xs[i]
    return best


def take(xs: list[int], n: int) -> list[int]:
    """The first n items, or all of them if there are fewer."""
    requires(n >= 0)
    ensures(lambda r: len(r) == min(n, len(xs)) and all(r[i] == xs[i] for i in range(len(r))))
    return xs[:n]


def drop(xs: list[int], n: int) -> list[int]:
    """Everything after the first n items."""
    requires(n >= 0)
    ensures(lambda r: len(r) == max(0, len(xs) - n) and all(r[i] == xs[i + n] for i in range(len(r))))
    return xs[n:]


def reversed_copy(xs: list[int]) -> list[int]:
    ensures(lambda r: len(r) == len(xs) and all(r[i] == xs[len(xs) - 1 - i] for i in range(len(xs))))
    return [xs[len(xs) - 1 - i] for i in range(len(xs))]


def repeated(x: int, n: int) -> list[int]:
    """A list with x in it n times."""
    requires(n >= 0)
    ensures(lambda r: len(r) == n and all(y == x for y in r))
    return [x for i in range(n)]


def with_item(xs: list[int], i: int, x: int) -> list[int]:
    """A copy with another item at one place."""
    requires(0 <= i < len(xs))
    ensures(lambda r: len(r) == len(xs) and r[i] == x and all(j == i or r[j] == xs[j] for j in range(len(xs))))
    out = list(xs)
    out[i] = x
    return out


def inserted(xs: list[int], i: int, x: int) -> list[int]:
    """A copy with one more item, placed before the item at i."""
    requires(0 <= i <= len(xs))
    ensures(lambda r: len(r) == len(xs) + 1 and r[i] == x)
    ensures(lambda r: all(r[j] == xs[j] for j in range(i)) and all(r[j + 1] == xs[j] for j in range(i, len(xs))))
    return xs[:i] + [x] + xs[i:]


def removed(xs: list[int], i: int) -> list[int]:
    """A copy without the item at i."""
    requires(0 <= i < len(xs))
    ensures(lambda r: len(r) == len(xs) - 1)
    ensures(lambda r: all(r[j] == xs[j] for j in range(i)) and all(r[j] == xs[j + 1] for j in range(i, len(r))))
    return xs[:i] + xs[i + 1 :]


def without(xs: list[int], x: int) -> list[int]:
    """The items that are not x."""
    ensures(lambda r: len(r) <= len(xs) and x not in r and all(y in xs for y in r) and all(y == x or y in r for y in xs))
    out: list[int] = []
    for i, y in enumerate(xs):
        invariant(len(out) <= i and all(z != x and z in xs for z in out) and all(xs[j] == x or xs[j] in out for j in range(i)))
        if y != x:
            before = len(out)
            out.append(y)
            assert out[before] == y
    return out


def is_prefix(xs: list[int], ys: list[int]) -> bool:
    """Whether ys starts with xs."""
    ensures(lambda r: r == (len(xs) <= len(ys) and all(xs[i] == ys[i] for i in range(min(len(xs), len(ys))))))
    if len(xs) > len(ys):
        return False
    for i in range(len(xs)):
        invariant(all(xs[j] == ys[j] for j in range(i)))
        if xs[i] != ys[i]:
            return False
    return True


def added(xs: list[int], ys: list[int]) -> list[int]:
    """Two lists of the same length, added item by item."""
    requires(len(xs) == len(ys))
    ensures(lambda r: len(r) == len(xs) and all(r[i] == xs[i] + ys[i] for i in range(len(xs))))
    return [xs[i] + ys[i] for i in range(len(xs))]


def swap(xs: list[int], i: int, j: int) -> None:
    """Exchange two items."""
    requires(0 <= i < len(xs) and 0 <= j < len(xs))
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)) and xs[i] == old(xs)[j] and xs[j] == old(xs)[i])
    ensures(lambda: all(k == i or k == j or xs[k] == old(xs)[k] for k in range(len(xs))))
    xs[i], xs[j] = xs[j], xs[i]


def fill(xs: list[int], x: int) -> None:
    """Put x at every place."""
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)) and all(y == x for y in xs))
    for i in range(len(xs)):
        invariant(len(xs) == len(old(xs)) and all(xs[j] == x for j in range(i)))
        xs[i] = x


def reverse(xs: list[int]) -> None:
    """Turn the list around."""
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)) and all(xs[i] == old(xs)[len(xs) - 1 - i] for i in range(len(xs))))
    n = len(xs)
    for i in range(n // 2):
        invariant(len(xs) == n and len(old(xs)) == n)
        invariant(all(xs[j] == old(xs)[n - 1 - j] and xs[n - 1 - j] == old(xs)[j] for j in range(i)))
        invariant(all(xs[j] == old(xs)[j] for j in range(i, n - i)))
        xs[i], xs[n - 1 - i] = xs[n - 1 - i], xs[i]
