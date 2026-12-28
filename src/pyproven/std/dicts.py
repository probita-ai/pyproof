"""Proved functions on dicts from texts to whole numbers, and on sets of whole numbers."""

from pyproven import ensures, invariant, modifies, old


def get_or(d: dict[str, int], key: str, otherwise: int) -> int:
    """The value of a key, or another value if the key is missing."""
    ensures(lambda r: (key in d and r == d[key]) or (key not in d and r == otherwise))
    return d.get(key, otherwise)


def count_up(d: dict[str, int], key: str) -> None:
    """Add 1 to the value of a key, which starts at 0 if it is missing."""
    modifies(d)
    ensures(lambda: key in d and d[key] == old(d).get(key, 0) + 1)
    ensures(lambda: all(k == key or (k in old(d) and d[k] == old(d)[k]) for k in d) and all(k in d for k in old(d)))
    d[key] = d.get(key, 0) + 1


def forget(d: dict[str, int], key: str) -> None:
    """Take a key out, if it is there."""
    modifies(d)
    ensures(lambda: key not in d and all(k in old(d) and d[k] == old(d)[k] for k in d) and all(k == key or k in d for k in old(d)))
    if key in d:
        del d[key]


def positions(keys: list[str]) -> dict[str, int]:
    """The last place of each text in a list."""
    ensures(lambda r: all(k in r for k in keys) and all(0 <= r[k] < len(keys) and keys[r[k]] == k for k in r))
    out: dict[str, int] = {}
    for i, key in enumerate(keys):
        invariant(all(keys[j] in out for j in range(i)) and all(0 <= out[k] < i and keys[out[k]] == k for k in out))
        out[key] = i
    return out


def to_set(xs: list[int]) -> set[int]:
    """The different items of a list."""
    ensures(lambda r: all(x in r for x in xs) and all(x in xs for x in r))
    out: set[int] = set()
    for i, x in enumerate(xs):
        invariant(all(xs[j] in out for j in range(i)) and all(y in xs for y in out))
        out.add(x)
    return out


def has_repeats(xs: list[int]) -> bool:
    """Whether some item is there more than once."""
    ensures(lambda r: r == any(xs[i] == xs[j] for i in range(len(xs)) for j in range(i)))
    seen: set[int] = set()
    for i, x in enumerate(xs):
        invariant(all(xs[j] in seen for j in range(i)) and all(any(xs[j] == y for j in range(i)) for y in seen))
        invariant(all(xs[k] != xs[j] for k in range(i) for j in range(k)))
        if x in seen:
            return True
        seen.add(x)
    return False
