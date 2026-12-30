"""`async` functions, which share nothing that can change with each other."""

import asyncio

import pytest

from pyproven import ensures, requires
from pyproven.runtime import ContractError, holds
from pyproven.verify import check

START = '''
import asyncio
from collections.abc import Callable
from dataclasses import dataclass
from pyproven import requires, ensures, invariant, decreases, modifies, raises, old


@dataclass(frozen=True)
class Item:
    price: int

    async def twice(self) -> int:
        ensures(lambda r: r == 2 * self.price)
        await asyncio.sleep(0)
        return self.price + self.price


async def fetch(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r == n * 2)
    await asyncio.sleep(0.1)
    return n * 2


async def named(n: int) -> str:
    ensures(lambda r: r == ("few" if n < 3 else "many"))
    return "few" if n < 3 else "many"


async def fails(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    if n < 0:
        raise ValueError("negative")
    return n


async def two(n: int) -> list[int]:
    ensures(lambda r: r == [n, n + 1])
    return [n, n + 1]


async def used(f: Callable[[int], int], n: int) -> int:
    ensures(lambda r: r == f(n))
    await asyncio.sleep(0)
    return f(n)


def plain(n: int) -> int:
    ensures(lambda r: r == n)
    return n
'''


def verdict(body: str, name: str) -> tuple[str, str, bool]:
    r = next(r for r in check(START + "\n\n" + body, 5000) if r.name == name)
    return r.status, r.message or "; ".join(f"{f.kind} {f.text}" for f in r.failures), r.terminates


def test_the_functions_themselves() -> None:
    got = {r.name: (r.status, r.message or r.failures) for r in check(START, 5000)}
    assert len(got) == 7 and {n for n, (s, _) in got.items() if s != "verified"} == set(), got


GOOD = {
    "one": "async def one(n: int) -> int:\n    requires(n > 0)\n    ensures(lambda r: r == 2 * n + 1)\n    return await fetch(n) + 1\n",
    "three": "async def three() -> list[int]:\n    ensures(lambda r: r == [2, 4, 6])\n    return await asyncio.gather(fetch(1), fetch(2), fetch(3))\n",
    "mixed": "async def mixed() -> str:\n    ensures(lambda r: r == 'few2')\n    s, n = await asyncio.gather(named(1), fetch(1))\n    return f'{s}{n}'\n",
    "caught": "async def caught(n: int) -> int:\n    ensures(lambda r: r == (n if n >= 0 else 0))\n    try:\n        return await fails(n)\n    except ValueError:\n        return 0\n",
    "own": "async def own(n: int) -> list[int]:\n    ensures(lambda r: r == [n, n + 1, 5])\n    xs = await two(n)\n    ys = await two(n)\n    ys.append(7)\n    await asyncio.sleep(1)\n    xs.append(5)\n    return xs\n",
    "all_of": "async def all_of(ns: tuple[int, int]) -> int:\n    requires(ns[0] >= 0 and ns[1] >= 0)\n    ensures(lambda r: r == 2 * ns[0] + 2 * ns[1])\n    total = 0\n    for i in range(2):\n        invariant(total == (0 if i == 0 else 2 * ns[0] if i == 1 else 2 * ns[0] + 2 * ns[1]))\n        total += await fetch(ns[0] if i == 0 else ns[1])\n    return total\n",
    "method": "async def method(x: Item) -> int:\n    ensures(lambda r: r == 2 * x.price)\n    return await x.twice()\n",
    "given": "async def given(k: int) -> int:\n    ensures(lambda r: r == 3 + k)\n    return await used(lambda x: x + k, 3)\n",
    "down": "async def down(n: int) -> int:\n    requires(n >= 0)\n    decreases(n)\n    ensures(lambda r: r == 0)\n    return 0 if n == 0 else await down(n - 1)\n",
}


@pytest.mark.parametrize("name", GOOD)
def test_good(name: str) -> None:
    status, said, ends = verdict(GOOD[name], name)
    assert status == "verified" and ends, said


BAD = {
    "shared": ("async def shared(xs: list[int]) -> int:\n    ensures(lambda r: r == len(xs))\n    n = len(xs)\n    await asyncio.sleep(1)\n    return n\n", "other tasks could change"),
    "forgot": ("async def forgot() -> int:\n    ensures(lambda r: r == 2)\n    return fetch(1)\n", "needs `await`"),
    "sync": ("def sync() -> int:\n    ensures(lambda r: r == 2)\n    fetch(1)\n    return 2\n", "needs `await`"),
    "not_async": ("async def not_async() -> int:\n    ensures(lambda r: r == 2)\n    return await plain(2)\n", "not async"),
    "in_all": ("async def in_all() -> bool:\n    ensures(lambda r: r)\n    return all(await fetch(i) >= 0 for i in range(3))\n", "cannot wait"),
    "needs": ("async def needs(n: int) -> int:\n    ensures(lambda r: r == 2 * n)\n    return await fetch(n)\n", "requires"),
    "raised": ("async def raised(n: int) -> int:\n    ensures(lambda r: r == n)\n    return await fails(n)\n", "raises"),
    "left_running": ("async def left_running(n: int) -> list[int]:\n    raises(ValueError, n < 0)\n    ensures(lambda r: len(r) == 2)\n    return await asyncio.gather(fails(n), fetch(1))\n", "leaves the others"),
    "not_a_tuple": ("async def not_a_tuple() -> tuple[str, int]:\n    ensures(lambda r: r == ('few', 2))\n    return await asyncio.gather(named(1), fetch(1))\n", "take the results"),
    "passed": ("async def passed() -> int:\n    ensures(lambda r: r == 2)\n    return await used(fetch, 1)\n", "is async"),
    "moving": ("async def moving() -> list[int]:\n    ensures(lambda r: r == [1, 2])\n    xs = [1]\n    return await asyncio.gather(used(lambda i: i + len(xs), 0), fetch(len(xs)))\n", "can change"),
    "forever": ("async def forever(n: float) -> int:\n    ensures(lambda r: r == 1)\n    await asyncio.sleep(n)\n    return 1\n", "at most a year"),
    "wrong": ("async def wrong() -> int:\n    ensures(lambda r: r == 3)\n    return await fetch(1)\n", "ensures"),
    "task": ("async def task() -> int:\n    ensures(lambda r: r == 2)\n    t = asyncio.create_task(fetch(1))\n    return await t\n", "not"),
    "own_sleep": ("asyncio.sleep = None\n\nasync def own_sleep() -> int:\n    ensures(lambda r: r == 2)\n    await asyncio.sleep(1)\n    return 2\n", ""),
    "streams": ("async def streams(n: int) -> int:\n    ensures(lambda r: r == n)\n    async for x in n:\n        pass\n    return n\n", "not supported"),
}


@pytest.mark.parametrize("name", BAD)
def test_bad(name: str) -> None:
    body, why = BAD[name]
    status, said, _ = verdict(body, name)
    assert status != "verified" and why in said, (status, said)


def test_the_good_ones_run() -> None:
    space: dict[str, object] = {"__name__": "x"}
    exec(START + "\n" + "\n".join(GOOD.values()), space)
    run = lambda text: asyncio.run(eval(text, space))  # noqa: E731
    assert run("three()") == [2, 4, 6] and run("mixed()") == "few2" and run("caught(-1)") == 0 and run("own(1)") == [1, 2, 5]
    assert run("all_of((1, 2))") == 6 and run("method(Item(4))") == 8 and run("given(4)") == 7 and run("down(3)") == 0


async def doubled(n: int) -> int:
    requires(n > 0)
    ensures(lambda r: r == 2 * n and n != 3)
    return n + n


def test_holds() -> None:
    assert holds(doubled, 2) == 4
    with pytest.raises(ContractError, match="does not allow"):
        holds(doubled, 0)
    with pytest.raises(ContractError, match="promises"):
        holds(doubled, 3)
