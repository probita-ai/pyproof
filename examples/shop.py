"""Objects that change, functions that take any type or another function, and functions that wait."""

import asyncio
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import TypeVar

from pyproven import ensures, invariant, modifies, old, raises, requires

T = TypeVar("T")


@dataclass
class Account:
    owner: str
    balance: int = 0
    history: list[int] = field(default_factory=list)

    def deposit(self, amount: int) -> None:
        requires(amount > 0)
        modifies(self)
        ensures(lambda: self.balance == old(self.balance) + amount)
        self.balance += amount
        self.history.append(amount)

    def withdraw(self, amount: int) -> None:
        requires(amount > 0)
        modifies(self)
        raises(ValueError, amount > self.balance)
        ensures(lambda: self.balance == old(self.balance) - amount)
        if amount > self.balance:
            raise ValueError("not enough")
        self.balance -= amount
        self.history.append(-amount)


def transfer(a: Account, b: Account, amount: int) -> None:
    requires(amount > 0)
    modifies(a, b)
    raises(ValueError, amount > a.balance)
    ensures(lambda: a.balance + b.balance == old(a.balance) + old(b.balance))
    a.withdraw(amount)
    b.deposit(amount)


def keep(wanted: Callable[[T], bool], xs: list[T]) -> list[T]:
    ensures(lambda r: all(wanted(x) and x in xs for x in r))
    out: list[T] = []
    for x in xs:
        invariant(all(wanted(y) and y in xs for y in out))
        if wanted(x):
            out.append(x)
    return out


def affordable(prices: list[int], budget: int) -> list[int]:
    ensures(lambda r: all(p <= budget for p in r))
    return keep(lambda p: p <= budget, prices)


def add_to(baskets: dict[str, list[int]], name: str, price: int) -> None:
    modifies(baskets)
    ensures(lambda: name in baskets and baskets[name][-1] == price)
    if name not in baskets:
        baskets[name] = []
    baskets[name].append(price)


async def price_of(item: int) -> int:
    ensures(lambda r: r == item * 10)
    await asyncio.sleep(0.1)
    return item * 10


async def total() -> int:
    ensures(lambda r: r == 30)
    a, b = await asyncio.gather(price_of(1), price_of(2))
    return a + b
