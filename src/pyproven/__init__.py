"""Contracts for Python functions. They do nothing when the program runs; `pyproven check` proves them."""

from collections.abc import Callable
from typing import TypeVar

__all__ = ["decreases", "ensures", "invariant", "modifies", "old", "raises", "requires"]

T = TypeVar("T")


def requires(condition: bool) -> None:
    """What callers must make sure of. Write it at the top of the function."""


def ensures(promise: Callable[..., bool]) -> None:
    """What holds for the result, as in `ensures(lambda r: r >= 0)`. Parameters mean the values passed in."""


def invariant(condition: bool) -> None:
    """What holds each time a loop is about to decide whether to go on. Write it at the top of the loop."""


def decreases(measure: int) -> None:
    """A whole number that gets smaller each time round, or with each recursive call, and is not negative."""


def modifies(*changed: object) -> None:
    """The parameters that the function changes. Write it at the top of the function."""


def raises(error: type[Exception], when: bool) -> None:
    """The function raises this error exactly when the condition holds. Write it at the top of the function."""


def old(value: T) -> T:
    """In `ensures` and `invariant`: the value as it was when the function was called."""
    return value
