# pyproven

Prove that Python functions keep their promises, for every input, with [Z3](https://github.com/Z3Prover/z3).

```
pip install pyproven
```

**[Documentation](https://probita-ai.github.io/pyproven/)**

**Early work:** it covers a part of Python. It is the Python counterpart of [tsproof](https://github.com/probita-ai/tsproof).

```python
from pyproven import ensures, requires

def clamp(x: int, lo: int, hi: int) -> int:
    requires(lo <= hi)
    ensures(lambda r: lo <= r <= hi)
    return max(lo, min(x, hi))
```

```
$ pyproven check examples
✓ verified    clamp  2/2 goals, always ends  examples/basics.py:6
```

## Contracts

| Write | Where | Meaning |
| --- | --- | --- |
| `requires(p)` | Top of a function | Callers must make sure of `p` |
| `ensures(lambda r: p)` | Top of a function | `p` holds for the result `r`. Parameters mean the values passed in. Use `lambda:` if nothing is returned |
| `invariant(p)` | Top of a loop | `p` holds each time the loop decides whether to go on |
| `decreases(n)` | Top of a `while` loop or a recursive function | `n` gets smaller each time and is not negative, so it ends |
| `modifies(xs, ...)` | Top of a function | It changes these lists, dicts, sets or objects, and no others that it was given |
| `raises(ValueError, p)` | Top of a function | It raises this error exactly when `p` holds at the start |
| `old(x)` | In `ensures` and `invariant` | `x` as it was when the function was called |
| `assert p` | Anywhere | Proved, not only tested |

```python
from pyproven import ensures, modifies, old, requires

def swap(xs: list[int], i: int, j: int) -> None:
    requires(0 <= i < len(xs) and 0 <= j < len(xs))
    modifies(xs)
    ensures(lambda: xs[i] == old(xs)[j] and xs[j] == old(xs)[i])
    xs[i], xs[j] = xs[j], xs[i]
```

Only functions with at least one of these contracts are checked. An `assert` in any other function is left alone.

In a `for i in range(a, b)` loop, an invariant is also checked with `i == b`, when the loop is done. Python works invariants out as the loop runs, and there `old(xs)` is `xs` as it is at that moment, so `old(xs)[0]` in an invariant also needs `xs` to have an item then. `all(...)` and `any(...)` can go over a `range`, a list, a text, a dict or a set.

The contracts do nothing when your program runs, but Python still works out what is passed to them, except inside `ensures(lambda ...)`. An `all(...)` there costs time.

Callers that are not checked can still break a `requires`. To catch those, turn on a check when the program starts, or set the environment variable `PYPROVEN_CHECK_REQUIRES=1`. A call that breaks one then raises a `ContractError`:

```python
from pyproven.runtime import check_requires

check_requires()
```

## What it checks

- Every promise, for every path
- Every index is in the list or text, and every key is in the dict. Negative indexes count from the end, as in Python
- Nothing that may be `None` is used as if it were not
- A list, dict, set or object changes only if the contract says so, also when it has two names
- Errors are raised exactly when `raises` says so. A caller either never causes one, handles it, or says that it raises it too
- Nothing is divided by zero. `//` and `%` round down, as in Python
- `requires` can be met by some input, and `ensures` says something

`int` has no upper limit in Python, so there is no overflow. A `float` is treated as the 64-bit number it is, with rounding, infinity and `nan`.

A result is `verified`, `not proved`, `unsupported`, or `conditional` if it relies on a function that is not proved. Only `verified` everywhere exits with 0. "May not end" means the promises hold if the function returns, but it is not proved that it does.

## Commands

| Command | What it does |
| --- | --- |
| `pyproven check src` | Proves every contract. Exits with 0 only if all of them hold |
| `pyproven diff src --base main` | Fails if a contract asks for more or promises less than at a git revision. The solver compares them, so other wording is fine |
| `pyproven audit src` | Makes small changes to each body, such as `<` to `<=`, and shows which ones the contract does not notice |

| Option | What it does |
| --- | --- |
| `--timeout MS` | How long the solver may think about each goal |
| `--tests FILE` | With `check`, writes each counterexample as a test for pytest, which fails until the function does what it promises. A file that was not written this way is left alone |
| `--jobs N` | How many processes to use. By default it depends on your computer, and small projects use one |
| `--no-cache` | Proves everything again. Otherwise a function is only looked at again if it, a contract it relies on or pyproven has changed |
| `--json` | Writes the results as JSON |
| `--github` | With `check` and `diff`, marks problems on the lines of a pull request. Together with `--json`, the marks go to the error output, so that the JSON stays clean |

Proofs are remembered in the cache folder of your user, never in the project, so nothing in a repository can claim to be proved. `PYPROVEN_CACHE` names another folder.

In a GitHub workflow, this does both `check` and, on pull requests, `diff`:

```yaml
- uses: actions/checkout@v7
- uses: probita-ai/pyproven@v0.8.0
  with:
    paths: src
```

## Proved functions to use

`pyproven.std` has 46 functions that are proved and always end. Callers can rely on their contracts.

```python
from pyproven.std.lists import index_of, swap
```

| Module | Functions |
| --- | --- |
| `lists` | `index_of`, `last_index_of`, `index_of_text`, `is_sorted`, `binary_search`, `maximum`, `minimum`, `take`, `drop`, `reversed_copy`, `repeated`, `with_item`, `inserted`, `removed`, `without`, `is_prefix`, `added`, `swap`, `fill`, `reverse` |
| `ints` | `clamp`, `sign`, `distance`, `in_range`, `is_even`, `divide_up`, `round_down_to`, `wrap`, `square_root`, `sum_to` |
| `strings` | `is_empty`, `surround`, `first_part`, `shorten`, `before`, `after`, `with_prefix`, `with_suffix`, `pad_start`, `pad_end` |
| `dicts` | `get_or`, `count_up`, `forget`, `positions`, `to_set`, `has_repeats` |

## What it supports

- `int`, `bool`, `str`, `float`, `list`, `dict`, `set`, `tuple[int, str]`, `int | None`, classes, with or without `@dataclass`, and type variables, all with type annotations
- `if`, `while`, `for` over a `range`, a list, a text, a dict, a set, `d.items()`, `d.values()` or `enumerate(...)`, `break`, `continue`, `return`, `assert`, `raise`
- `try` with `except KeyError:`, `except (KeyError, IndexError) as e:`, `except Exception:`, `else` and `finally`
- `match` with values, `None`, `|`, `[first, *rest]`, tuples, classes as in `case Item(price=p)`, and `if` after a case
- `with` for classes with `__enter__` and `__exit__`, and for `suppress(KeyError)` from `contextlib`
- Arithmetic, comparisons, also of texts with `<`, `and`, `or`, `not`, `in`, `a if c else b`, slices, f-strings, `[f(x) for x in xs]` without `if`
- `len`, `abs`, `min`, `max`, `str`, `list(d)` for the keys of a dict or set, and copies with `list(xs)`, `dict(d)`, `set(s)` or `.copy()`
- On lists, also inside other lists, dicts and objects as in `grid[i][j] = x`: `append`, `extend`, `pop()`, `clear`, `xs[i] = x`, `+=`. On dicts: `d[k] = v`, `del d[k]`, `get`, `pop`, `clear`. On sets: `add`, `remove`, `discard`, `clear`
- On texts: `startswith`, `endswith`, `find`, `removeprefix`, `removesuffix`
- Calls to functions and methods with contracts in the same file, in other files of the project, and in `pyproven.std`, by name or through the file as in `prices.total(x)`
- `async def`, `await`, `asyncio.sleep` and `asyncio.gather`

Anything else is refused with the line it is on. It is never guessed.

Not supported: generators, `import *`, decorators of your own, and giving an object to a function that takes the class it is based on. A whole number and a float can't be mixed, except for numbers written in the code, as in `x / 2`.

## Errors that are handled

```python
from pyproven import ensures

def price_or(name: str, prices: dict[str, int], otherwise: int) -> int:
    ensures(lambda r: r == (prices[name] if name in prices else otherwise))
    try:
        return prices[name]
    except KeyError:
        return otherwise
```

A handler takes the errors of `raise`, of functions with `raises`, and of `d[k]`, `xs[i]`, `pop`, `remove`, `del`, `/`, `//` and `%`. Each handler is proved for how things are when the error comes.

- If a function that changes a list ends in an error, nothing is known about what is in that list
- What `[...]`, `all(...)` and `any(...)` work out must not fail, also inside `try`. Neither must an `assert`
- A wrong type or `None`, an `assert` that fails and a broken `requires` are never left to a handler. It is still proved that they don't happen
- `with suppress(KeyError):` is proved like `try` with `except KeyError: pass`
- `finally` runs however the body is left, and what it does is proved for each of those ways
- `e` can only be used in the message of another error, as `{e}` in an f-string, `str(e)`, `repr(e)` or on its own, as in `raise ValueError(f"no price: {e}") from e`

## Classes and methods

```python
from dataclasses import dataclass
from pyproven import ensures, modifies, old, raises, requires

@dataclass
class Account:
    owner: str
    balance: int = 0

    def withdraw(self, amount: int) -> None:
        requires(amount > 0)
        modifies(self)
        raises(ValueError, amount > self.balance)
        ensures(lambda: self.balance == old(self.balance) - amount)
        if amount > self.balance:
            raise ValueError("not enough")
        self.balance -= amount
```

- A method is like any other function, with the object as its first parameter. Only methods with a contract can be called in checked functions
- Fields that a method never changes stay as they are for its callers, so its contract doesn't have to say so. `diff` tells when a method starts to change one more
- Fields can hold lists, dicts, sets and other objects, except in a frozen class. `field(default_factory=list)` works, also with `dict` and `set`
- What is put into a field or a list must be new or a copy, such as `list(xs)`, or `[list(row) for row in grid]` for lists in a list, if the function changes anything. Otherwise two places could hold the same list, and a change to one would go unseen
- Properties and static methods can be there, but checked functions can't use them. `eq=False`, `order=True`, `__post_init__` and most other methods with `__` around their name are not supported

### Classes with an `__init__` of their own, and classes based on others

```python
from pyproven import ensures, modifies, old

class Counter:
    def __init__(self, start: int) -> None:
        ensures(lambda: self.count == start and self.seen == [])
        self.count = start
        self.seen: list[int] = []

    def add(self, n: int) -> None:
        modifies(self)
        ensures(lambda: self.count == old(self.count) + n)
        self.count += n
        self.seen.append(n)

class Limited(Counter):
    def __init__(self, start: int, most: int) -> None:
        ensures(lambda: self.count == start and self.most == most)
        super().__init__(start)
        self.most = most

    def add(self, n: int) -> None:
        modifies(self)
        ensures(lambda: self.count == min(old(self.count) + n, self.most))
        super().add(n)
        self.count = min(self.count, self.most)
```

- `__init__` needs a contract before checked functions can make an object. It must give every field a value on every path, and `self` can't be used as a whole before that
- The fields are those with a type in the class or in `__init__`, as in `self.seen: list[int] = []`, and those that get a parameter, a copy of one, a number, a text, `True` or `False`
- Two objects of such a class can't be compared with `==`, since Python asks whether they are the same object. Compare their fields
- Values that belong to the class itself, as in `count = 0` outside `__init__`, are not supported. If code replaces something in a class, as in `Counter.add = other`, checked functions can't use that class
- A class can be based on one other class in the same file, if both are dataclasses, both frozen dataclasses, or both have no decorator
- A class has to keep the promises that it writes itself, not those of the class above it. Inherited methods are proved again for each class, since they may call others that it replaces. They are listed under the name of that class, and those that only `super()` reaches as `Counter.add in Limited`
- So an object can't be given to a function that takes the class above its own. A method can return `self` as `Self`, from `typing`

### Generic classes

```python
from dataclasses import dataclass, field
from typing import Generic, TypeVar
from pyproven import ensures, modifies, old

T = TypeVar("T")

@dataclass
class Stack(Generic[T]):
    items: list[T] = field(default_factory=list)

    def push(self, x: T) -> None:
        modifies(self)
        ensures(lambda: self.items == old(self.items) + [x])
        self.items.append(x)

def one(n: int) -> Stack[int]:
    ensures(lambda r: r.items == [n])
    s: Stack[int] = Stack()
    s.push(n)
    return s
```

`class Stack[T]` works too, in Python 3.12 and later. What `T` can be is the same as for generic functions, below. Where it is not clear from the fields that are given, say it, as in `Stack[int]()` or `s: Stack[int] = Stack()`. A class with an `__init__` of its own always needs that. Generic classes can't be based on other classes, or the other way round.

### `with`

```python
from pyproven import ensures, modifies, requires

class Door:
    def __init__(self) -> None:
        ensures(lambda: not self.open)
        self.open = False

    def __enter__(self) -> None:
        requires(not self.open)
        modifies(self)
        ensures(lambda: self.open)
        self.open = True

    def __exit__(self, *args) -> None:
        modifies(self)
        ensures(lambda: not self.open)
        self.open = False

def visit(door: Door) -> None:
    requires(not door.open)
    modifies(door)
    ensures(lambda: not door.open)
    with door:
        assert door.open
```

`__exit__` is proved for every way out of the body, as `finally` is. It must return nothing, since it could hide an error otherwise, and it can't use the error that Python gives it. `async with` is not supported. The object can be new, have a name, or be in a field, as in `with self.door:`, if the body neither changes that object nor puts another one there. One that is in a list is refused.

## Any type, and functions as arguments

```python
from collections.abc import Callable
from typing import TypeVar
from pyproven import ensures, invariant

T = TypeVar("T")

def keep(wanted: Callable[[T], bool], xs: list[T]) -> list[T]:
    ensures(lambda r: all(wanted(x) for x in r))
    out: list[T] = []
    for x in xs:
        invariant(all(wanted(y) for y in out))
        if wanted(x):
            out.append(x)
    return out

def affordable(prices: list[int], budget: int) -> list[int]:
    ensures(lambda r: all(p <= budget for p in r))
    return keep(lambda p: p <= budget, prices)
```

A generic function is proved once, for every type. `def keep[T](...)` works too, in Python 3.12 and later.

- `T` can be any type whose values can't change and are not `None`. If the function compares such values, `T` can't be or hold a `float`, because `nan` is not equal to itself
- Type variables with a bound or a list of types are not supported
- As a `Callable`, you can give a lambda, a function with a contract, or `len`, `abs`, `str`, `min` or `max`. It takes and gives values that can't change
- The function you give must work for every value of the type, since it isn't known which ones it will get. `lambda x: 10 // x` is refused, and so is a function whose `requires` some value breaks
- A lambda can't call functions with contracts. Give the function itself instead
- A function can also return one:

```python
from collections.abc import Callable
from pyproven import ensures

def adder(n: int) -> Callable[[int], int]:
    ensures(lambda f: lambda x: f(x) == x + n)
    return lambda x: x + n

def seven() -> int:
    ensures(lambda r: r == 7)
    return adder(3)(4)
```

- `ensures(lambda f: lambda x: ...)` promises something about the returned function for every `x`. What it returns can be a lambda, a function with a contract, or a function inside this one that is a single `return`. The variables that it uses may not get another value later
- `--tests` writes no test for a function that returns one, since a test can't try every `x`
- A function with a contract must be proved to always end before it can be given to another one. Otherwise what uses it is `conditional`

## Functions that wait

```python
import asyncio
from pyproven import ensures

async def price_of(item: int) -> int:
    ensures(lambda r: r == item * 10)
    await asyncio.sleep(0.1)
    return item * 10

async def total() -> int:
    ensures(lambda r: r == 30)
    a, b = await asyncio.gather(price_of(1), price_of(2))
    return a + b
```

- An `async` function can't take a list, dict, set or object that can change, since other tasks could change it while this one waits. It can make and return them
- `await` goes right before the call of an `async` function with a contract, `asyncio.sleep` or `asyncio.gather`. Tasks, `async for` and `async with` are not supported
- Functions with `raises` can't be used in `asyncio.gather`, because an error in one leaves the others running

## Other files

```python
from shop import prices
from shop.models import Item

def cost(item: Item) -> int:
    ensures(lambda r: r == item.price * 2)
    return prices.total(item, 2)
```

Functions with contracts and classes can be imported by name, also with `as`, with a relative import such as `from .prices import total`, and through an `__init__.py`. They can also be used through their file, as `prices.total(...)` after `from shop import prices` or `import shop.prices as prices`, and as `shop.prices.total(...)` after `import shop.prices`. The same goes for types, as in `item: models.Item`. A function from another file is proved in that file. If it isn't proved, what uses it is `conditional`.

- Imports are looked up from the folder of the file, from each folder above it up to the one with `.git`, or else the last one with `pyproject.toml` or `setup.py`, and from `src` next to those
- If more than one file fits, or none, using the name is refused. So is anything from a file that Python would load twice, as `shop.models` and as `src.shop.models`, or from a package that changes its `__path__`
- A function in an `__init__.py` can't have the name of a file or folder in that package, unless it comes from that file. Python replaces it when that file is imported
- `shop.prices.total(...)` needs `import shop.prices` in the same file, or in `shop/__init__.py` an import such as `from . import prices`. With only `import shop`, that file may not be loaded
- If the `__init__.py` of a package gives another meaning to the name of one of its files, using that file as `shop.prices` is refused. So is `from shop import prices` if that `__init__.py` has a `__getattr__`
- When two files import each other, the one with a class can't use functions of the other that take or return that class. Python has two copies of the class if that file is the one you start
- Contracts themselves are always imported by name, as in `from pyproven import requires`
- Imports must be at the top level of the file, not inside `if` or `try`

## Limits

- Types are taken from the annotations. Python doesn't check those, so use a type checker too. A parameter that says `float` must be given a float, not a whole number
- A list, dict, set or object in `modifies` must not also be passed as another argument, or be inside one. Neither may one list or object be in two places inside it, as in `[row, row]`. Calls in checked functions are proved not to
- An object is taken to be of exactly the class that is written. Code that is not checked can also give one of a class based on it, whose methods may do something else
- A function given as an argument by code that is not checked must always give an answer, the same one for the same values, and change nothing
- An `async` function that is cancelled or runs into a timeout ends early, without what it promises
- Characters above U+2FFFF are not covered
- Turning whole numbers of more than 4300 digits into text raises an error in Python, which is not covered
- The order of a dict or set is taken as unknown, also where Python keeps it
- Running out of memory or stack is not covered, also where `except Exception` or `except RuntimeError` would handle it
- Code that replaces a function or a builtin while the program runs is not always seen. The plain ways of doing so are refused, in the file itself and in the files of the project that run when it is imported. Any other file that does so is not noticed. Setting a plain variable of another file, as in `config.DEBUG = True`, is fine. Changes through a function parameter or a mocking library are not seen
- An installed package, or a file in a folder that the program adds to `sys.path`, is not seen. If it has the same name as a file of the project, Python may use that one instead
- Which name a file of a package is imported by, as `shop.models` or as `src.shop.models`, is taken from the imports at the top level of the files that are checked together. Check the whole project at once. If only an import inside a function, `if` or `try` uses another name, that is not noticed
- A list must not be changed by another thread during a call

## Work on it

```
uv venv && uv pip install -e . pytest
.venv/bin/pytest
```

`tests/fuzz.py`, `tests/fuzz_values.py`, `tests/fuzz_classes.py` and `tests/fuzz_init.py` write random functions, run them, and report any proof that a real run contradicts. `tests/fuzz_modules.py` does the same with random files and imports, and with `--classes` for classes that files share. `tests/all_pairs.py` leaves nothing to chance: it tries every way to look at a list or object with every way to change it. All of it takes some minutes, and `--part 1/8` does a part.

`python scripts/site.py` writes the documentation to `site/`. It is made from this file and from the library, and published on each push to `main`.

To release, change the version in `pyproject.toml`, `action.yml` and the workflow example above on a branch, merge it, then push a tag such as `v0.8.0` from `main`. A workflow runs the tests and publishes that version to PyPI.
