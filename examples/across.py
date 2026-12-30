"""Functions from another file, proved there and used here."""

import changing
from changing import price, withdraw

from pyproven import ensures, modifies, raises


def buy(accounts: dict[str, int], name: str, item: str, prices: dict[str, int]) -> int:
    raises(KeyError, item not in prices or name not in accounts)
    raises(ValueError, item in prices and name in accounts and (prices[item] < 0 or prices[item] > accounts[name]))
    modifies(accounts)
    ensures(lambda r: r == accounts[name] and r >= 0)
    withdraw(accounts, name, price(item, prices))
    return accounts[name]


def cheapest(a: str, b: str, prices: dict[str, int]) -> int:
    ensures(lambda r: r <= (prices[a] if a in prices else 0) and r <= (prices[b] if b in prices else 0))
    return min(changing.price_or(a, prices, 0), changing.price_or(b, prices, 0))
