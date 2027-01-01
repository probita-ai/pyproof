"""Classes for `holds`."""

from pyproven import ensures, modifies, old


class Counter:
    def __init__(self, n: int) -> None:
        ensures(lambda: self.n == n)
        self.n = n

    def add(self) -> int:
        modifies(self)
        ensures(lambda r: r == old(self.n) + 1 and self.n == r)
        self.n += 1
        return self.n


class Bad:
    def __init__(self, n: int) -> None:
        ensures(lambda: self.n == n)
        self.n = n + 1


def looks(c: Counter, more: list[Counter] | None = None) -> int:
    ensures(lambda r: r == c.n)
    if c.n == 99:
        c.n = 98
    if more:
        more[0].n += 1
        c.n += 1
    return c.n
