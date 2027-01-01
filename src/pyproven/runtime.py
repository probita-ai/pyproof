"""Contracts while a program runs: `check_requires` for callers that are not proved, and `holds` for tests."""

from __future__ import annotations

import ast
import asyncio
import builtins
import inspect
import os
import sys
import textwrap
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from copy import deepcopy
from dataclasses import fields, is_dataclass
from typing import Any


class ContractError(AssertionError):
    """A function was called with something that its `requires` does not allow, or did not do what it promises."""


checking = os.environ.get("PYPROVEN_CHECK_REQUIRES", "") not in ("", "0")


def check_requires(on: bool = True) -> None:
    """From now on, `requires(...)` raises a ContractError if its condition does not hold."""
    global checking
    checking = on


def broken(depth: int = 2) -> ContractError:
    frame = sys._getframe(depth)
    return ContractError(f"{frame.f_code.co_name} was called with something that its requires(...) in line {frame.f_lineno} of {frame.f_code.co_filename} does not allow")


@contextmanager
def checked() -> Iterator[None]:
    before = checking
    check_requires(True)
    try:
        yield
    finally:
        check_requires(before)


class Before(ast.NodeTransformer):
    """Lets `old(xs)` look at copies made before the call."""

    def __init__(self, params: set[str]) -> None:
        self.params, self.inside, self.hidden = params, False, list[str]()

    def visit_Call(self, n: ast.Call) -> ast.AST:
        if isinstance(n.func, ast.Name) and n.func.id == "old" and len(n.args) == 1:
            outer, self.inside = self.inside, True
            x = self.visit(n.args[0])
            self.inside = outer
            return x
        return self.generic_visit(n)

    def hiding(self, n: ast.AST) -> ast.AST:
        # A variable of its own can have the name of a parameter.
        own = [x.id for g in getattr(n, "generators", []) for x in ast.walk(g.target) if isinstance(x, ast.Name)]
        self.hidden += own
        out = self.generic_visit(n)
        del self.hidden[len(self.hidden) - len(own) :]
        return out

    visit_GeneratorExp = visit_ListComp = visit_SetComp = visit_DictComp = hiding

    def visit_Name(self, n: ast.Name) -> ast.AST:
        return ast.copy_location(ast.Name(f"old {n.id}", n.ctx), n) if self.inside and n.id in self.params and n.id not in self.hidden else n


def differs(a: Any, b: Any, seen: frozenset[int] = frozenset()) -> bool:
    """Whether something is not what it was. Objects that only equal themselves are compared by what is in them."""
    # Something can be in itself.
    if a is b or id(a) in seen:
        return False
    seen |= {id(a)}
    if type(a) is not type(b):
        return True
    if isinstance(a, list | tuple):
        return len(a) != len(b) or any(differs(x, y, seen) for x, y in zip(a, b))
    if isinstance(a, dict):
        return a.keys() != b.keys() or any(differs(v, b[k], seen) for k, v in a.items())
    if is_dataclass(a):
        return any(differs(getattr(a, f.name), getattr(b, f.name), seen) for f in fields(a))
    if type(a).__eq__ is object.__eq__:
        return differs(getattr(a, "__dict__", None), getattr(b, "__dict__", None), seen)
    return bool(a != b)


def holds(f: Callable[..., Any], /, *args: Any, **kwargs: Any) -> Any:
    """Call a function and see whether it does all that its contract says. Raises a ContractError if not.

    An error that the function should not raise comes through as it is. Gives back the result, or None after an error that
    the contract asks for. With a class, this calls its `__init__` and gives back the new object.
    """
    if inspect.isclass(f):
        new = f.__new__(f)
        holds(f.__init__, new, *args, **kwargs)
        return new
    if inspect.ismethod(f):
        f, args = f.__func__, (f.__self__, *args)
    tree = ast.parse(textwrap.dedent(inspect.getsource(f))).body[0]
    if not isinstance(tree, ast.FunctionDef | ast.AsyncFunctionDef):
        raise TypeError(f"{f} is not a function with a contract")
    given = inspect.signature(f).bind(*args, **kwargs)
    given.apply_defaults()
    now: dict[str, Any] = dict(given.arguments)
    before: dict[str, Any] = deepcopy(now)

    def work_out(x: ast.expr, **more: Any) -> Any:
        x = Before(set(now)).visit(deepcopy(x))
        names = {**f.__globals__, **now, **{f"old {k}": v for k, v in before.items()}, **more}
        return eval(compile(ast.fix_missing_locations(ast.Expression(x)), f.__code__.co_filename, "eval"), names)

    contracts: dict[str, list[list[ast.expr]]] = {k: [] for k in ("requires", "ensures", "raises", "modifies", "decreases")}
    for s in tree.body:
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant):
            continue
        if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Call) and isinstance(s.value.func, ast.Name) and s.value.func.id in contracts):
            break
        contracts[s.value.func.id].append(s.value.args)
    for [x] in contracts["requires"]:
        if not work_out(x):
            raise ContractError(f"{f.__name__} does not allow this: requires({ast.unparse(x)})")
    expected = tuple(getattr(builtins, ast.unparse(error)) for error, when in contracts["raises"] if work_out(when))
    with checked():
        try:
            result = f(*given.args, **given.kwargs)
            if inspect.iscoroutine(result):
                result = asyncio.run(result)
        except expected as e:
            if type(e) in expected:
                return None
            raise
    if expected:
        raise ContractError(f"{f.__name__} should raise {expected[0].__name__} here")
    if result is None and tree.returns and "None" not in ast.unparse(tree.returns):
        raise ContractError(f"{f.__name__} returns nothing here")
    for [x] in contracts["ensures"]:
        assert isinstance(x, ast.Lambda)
        if not work_out(x.body, **{a.arg: result for a in x.args.args}):
            raise ContractError(f"{f.__name__} promises {ast.unparse(x.body)}, " + ("which does not hold" if result is None else f"but the result is {result!r}"))
    changed = {ast.unparse(x) for xs in contracts["modifies"] for x in xs}
    if f.__name__ == "__init__":
        changed.add(next(iter(now)))
    for name, was in before.items():
        if name not in changed and differs(was, now[name]):
            raise ContractError(f"{f.__name__} changes {name} without saying so")
    return result
