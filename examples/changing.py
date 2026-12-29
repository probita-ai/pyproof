"""Functions on lists that change, dicts, texts and errors, all proved."""

from dataclasses import dataclass

from pyproven import ensures, invariant, modifies, old, raises, requires
from pyproven.std.lists import index_of


@dataclass(frozen=True)
class Item:
    name: str
    price: int


def with_discount(item: Item, percent: int) -> Item:
    requires(item.price >= 0 and 0 <= percent <= 100)
    ensures(lambda r: r.name == item.name and 0 <= r.price <= item.price)
    return Item(item.name, item.price - item.price * percent // 100)


def total(prices: list[int]) -> int:
    requires(all(p >= 0 for p in prices))
    ensures(lambda r: r >= 0 and all(p <= r for p in prices))
    out = 0
    for i, p in enumerate(prices):
        invariant(out >= 0 and all(prices[j] <= out for j in range(i)))
        out += p
    return out


def replace_all(xs: list[int], a: int, b: int) -> None:
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)))
    ensures(lambda: all(xs[i] == (b if old(xs)[i] == a else old(xs)[i]) for i in range(len(xs))))
    for i in range(len(xs)):
        invariant(len(xs) == len(old(xs)))
        invariant(all(xs[j] == (b if old(xs)[j] == a else old(xs)[j]) for j in range(i)))
        invariant(all(xs[j] == old(xs)[j] for j in range(i, len(xs))))
        if xs[i] == a:
            xs[i] = b


def withdraw(accounts: dict[str, int], name: str, amount: int) -> None:
    raises(KeyError, name not in accounts)
    raises(ValueError, name in accounts and (amount < 0 or amount > accounts[name]))
    modifies(accounts)
    ensures(lambda: accounts[name] == old(accounts)[name] - amount and accounts[name] >= 0)
    ensures(lambda: all(n == name or accounts[n] == old(accounts)[n] for n in old(accounts)))
    if name not in accounts:
        raise KeyError(name)
    if amount < 0 or amount > accounts[name]:
        raise ValueError("not enough")
    accounts[name] -= amount


def move_to_front(xs: list[int], x: int) -> list[int]:
    ensures(lambda r: len(r) == len(xs) and (x not in xs or r[0] == x))
    i = index_of(xs, x)
    if i is None:
        return list(xs)
    return [x] + xs[:i] + xs[i + 1 :]


def price(text: str, prices: dict[str, int]) -> int:
    raises(KeyError, text not in prices)
    ensures(lambda r: r == prices[text])
    if text not in prices:
        raise KeyError(text)
    return prices[text]


def price_of_two(a: str, b: str, prices: dict[str, int]) -> int:
    raises(KeyError, a not in prices or b not in prices)
    ensures(lambda r: r == prices[a] + prices[b])
    return price(a, prices) + price(b, prices)


def cheapest(prices: dict[str, int]) -> str | None:
    ensures(lambda r: r is None or (r in prices and all(prices[r] <= prices[n] for n in prices)))
    names = list(prices)
    best: str | None = None
    for i in range(len(names)):
        invariant(best is None and i == 0 or best is not None and best in prices and all(prices[best] <= prices[names[j]] for j in range(i)))
        if best is None or prices[names[i]] < prices[best]:
            best = names[i]
    return best


def price_or(text: str, prices: dict[str, int], otherwise: int) -> int:
    ensures(lambda r: r == (prices[text] if text in prices else otherwise))
    try:
        return prices[text]
    except KeyError:
        return otherwise
