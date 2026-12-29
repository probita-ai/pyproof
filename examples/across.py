"""Functions from another file, proved there and used here."""

from changing import price, withdraw

from pyproven import ensures, modifies, raises


def buy(accounts: dict[str, int], name: str, item: str, prices: dict[str, int]) -> int:
    raises(KeyError, item not in prices or name not in accounts)
    raises(ValueError, item in prices and name in accounts and (prices[item] < 0 or prices[item] > accounts[name]))
    modifies(accounts)
    ensures(lambda r: r == accounts[name] and r >= 0)
    withdraw(accounts, name, price(item, prices))
    return accounts[name]
