"""Classes with an `__init__`, a class based on another one, a generic class, `with` and `match`."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Generic, TypeVar

from pyproven import ensures, modifies, old, raises, requires

T = TypeVar("T")


class Account:
    def __init__(self, owner: str, balance: int = 0) -> None:
        raises(ValueError, balance < 0)
        ensures(lambda: self.owner == owner and self.balance == balance)
        if balance < 0:
            raise ValueError("start with nothing or more")
        self.owner = owner
        self.balance = balance

    def pay_in(self, amount: int) -> None:
        requires(amount > 0)
        modifies(self)
        ensures(lambda: self.balance == old(self.balance) + amount)
        self.balance += amount


class Savings(Account):
    """Counts how often something is paid in."""

    def __init__(self, owner: str) -> None:
        ensures(lambda: self.owner == owner and self.balance == 0 and self.times == 0)
        super().__init__(owner)
        self.times = 0

    def pay_in(self, amount: int) -> None:
        requires(amount > 0)
        modifies(self)
        ensures(lambda: self.balance == old(self.balance) + amount and self.times == old(self.times) + 1)
        super().pay_in(amount)
        self.times += 1


def save_twice(owner: str, amount: int) -> Savings:
    requires(amount > 0)
    ensures(lambda r: r.balance == 2 * amount and r.times == 2)
    s = Savings(owner)
    s.pay_in(amount)
    s.pay_in(amount)
    return s


@dataclass
class Stack(Generic[T]):
    items: list[T] = field(default_factory=list)

    def push(self, x: T) -> None:
        modifies(self)
        ensures(lambda: self.items == old(self.items) + [x])
        self.items.append(x)

    def pop(self) -> T:
        requires(len(self.items) > 0)
        modifies(self)
        ensures(lambda r: r == old(self.items)[-1] and self.items == old(self.items)[:-1])
        return self.items.pop()


def last_word(a: str, b: str) -> str:
    ensures(lambda r: r == b)
    s = Stack[str]()
    s.push(a)
    s.push(b)
    return s.pop()


@dataclass
class Gate:
    open: bool = False

    def __enter__(self) -> None:
        requires(not self.open)
        modifies(self)
        ensures(lambda: self.open)
        self.open = True

    def __exit__(self, *args: object) -> None:
        modifies(self)
        ensures(lambda: not self.open)
        self.open = False


def through(gate: Gate, people: list[str]) -> int:
    requires(not gate.open)
    modifies(gate)
    ensures(lambda r: r == len(people) and not gate.open)
    with gate:
        return len(people)


def describe(orders: list[int]) -> str:
    ensures(lambda r: (r == "none") == (len(orders) == 0))
    match orders:
        case []:
            return "none"
        case [0]:
            return "one, for nothing"
        case [_]:
            return "one"
        case _:
            return "many"


def at_least(low: int) -> Callable[[int], int]:
    ensures(lambda f: lambda x: f(x) >= low and f(x) >= x)
    return lambda x: max(x, low)


def first_by_name(a: str, b: str) -> str:
    ensures(lambda r: r <= a and r <= b and (r == a or r == b))
    return a if a <= b else b
