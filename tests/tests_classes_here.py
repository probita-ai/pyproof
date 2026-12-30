"""A class for test_classes.py, in a file because `holds` reads its source."""

from dataclasses import dataclass

from pyproven import ensures, modifies, old, requires


@dataclass
class Counter:
    n: int

    def add(self, k: int) -> int:
        requires(k > 0)
        modifies(self)
        ensures(lambda r: r == old(self.n) + k and self.n == r)
        self.n += k
        return self.n

    def quiet(self) -> int:
        ensures(lambda r: r > 0)
        self.n += 1
        return self.n
