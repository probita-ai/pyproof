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
| `modifies(xs, ...)` | Top of a function | It changes these lists, dicts or sets, and no others that it was given |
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

## What it checks

- Every promise, for every path
- Every index is in the list or text, and every key is in the dict. Negative indexes count from the end, as in Python
- Nothing that may be `None` is used as if it were not
- A list, dict or set changes only if the contract says so, also when it has two names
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

Options: `--timeout MS`, `--json`, and `--github` for `check` and `diff`, which marks problems on the lines of a pull request.

In a GitHub workflow, this does both `check` and, on pull requests, `diff`:

```yaml
- uses: actions/checkout@v7
- uses: probita-ai/pyproven@v0.6.0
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

- `int`, `bool`, `str`, `float`, `list`, `dict`, `set`, `tuple[int, str]`, `int | None`, and classes with `@dataclass(frozen=True)`, all with type annotations
- `if`, `while`, `for` over a `range`, a list, a text, a dict, a set, `d.items()`, `d.values()` or `enumerate(...)`, `break`, `continue`, `return`, `assert`, `raise`
- `try` with `except KeyError:`, `except (KeyError, IndexError) as e:`, `except Exception:` and `else`
- Arithmetic, comparisons, `and`, `or`, `not`, `in`, `a if c else b`, slices, f-strings, `[f(x) for x in xs]` without `if`
- `len`, `abs`, `min`, `max`, `str`, `list(d)` for the keys of a dict or set, and copies with `list(xs)`, `dict(d)`, `set(s)` or `.copy()`
- On lists: `append`, `extend`, `pop()`, `clear`, `xs[i] = x`, `+=`. On dicts: `d[k] = v`, `del d[k]`, `get`, `pop`, `clear`. On sets: `add`, `remove`, `discard`, `clear`
- On texts: `startswith`, `endswith`, `find`, `removeprefix`, `removesuffix`
- Calls to functions with contracts in the same file, in other files of the project, and in `pyproven.std`, by name or through the file as in `prices.total(x)`

Anything else is refused with the line it is on. It is never guessed.

Not supported yet: `finally`, classes that change, functions as arguments, generic functions, `async`, comparing texts with `<`, and changing a list inside a list. A whole number and a float can't be mixed, except for numbers written in the code, as in `x / 2`.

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
- `e` can only be used in the message of another error, as `{e}` in an f-string, `str(e)`, `repr(e)` or on its own, as in `raise ValueError(f"no price: {e}") from e`

## Other files

```python
from shop import prices
from shop.models import Item

def cost(item: Item) -> int:
    ensures(lambda r: r == item.price * 2)
    return prices.total(item, 2)
```

Functions with contracts and frozen dataclasses can be imported by name, also with `as`, with a relative import such as `from .prices import total`, and through an `__init__.py`. They can also be used through their file, as `prices.total(...)` after `from shop import prices` or `import shop.prices as prices`, and as `shop.prices.total(...)` after `import shop.prices`. The same goes for types, as in `item: models.Item`. A function from another file is proved in that file. If it isn't proved, what uses it is `conditional`.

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
- A list, dict or set in `modifies` must not also be passed as another argument, or be inside one. Calls in checked functions are proved not to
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

`tests/fuzz.py` and `tests/fuzz_values.py` write random functions, run them, and report any proof that a real run contradicts. `tests/fuzz_modules.py` does the same with random files and imports, and with `--classes` for classes that files share.

`python scripts/site.py` writes the documentation to `site/`. It is made from this file and from the library, and published on each push to `main`.

To release, change the version in `pyproject.toml`, `action.yml` and the workflow example above on a branch, merge it, then push a tag such as `v0.6.0` from `main`. A workflow runs the tests and publishes that version to PyPI.
