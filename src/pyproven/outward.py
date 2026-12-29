"""Finds code that changes what is in other files, such as `lib.total = other`.

Reading something is never a reason to refuse, and neither is setting a plain variable, as in `config.DEBUG = True`:
checked functions cannot use those. Not every way of changing things can be seen.
"""

from __future__ import annotations

import ast
import builtins
from collections.abc import Iterator
from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .module import Module

# Setting these on anything makes no difference to what it does when it is called or compared.
HARMLESS = {"__name__", "__qualname__", "__module__", "__doc__", "__wrapped__", "__dict__", "__cause__", "__context__", "__suppress_context__", "__traceback__", "__signature__", "__notes__"}
CODE = {"__code__", "__defaults__", "__kwdefaults__"}
MUTATORS = {"update", "insert", "append", "extend", "pop", "popitem", "setdefault", "clear", "remove", "reverse", "sort", "__setitem__", "__delitem__"}


@dataclass
class Thing:
    """What an expression stands for: a "file", all "names" of a file as a dict, a "class", a "function", or "other"."""

    kind: str
    # Not known for a file that could be any.
    file: Module | None = None
    # Whether this may be any file at all, or what every file shares.
    any: bool = False
    # For a "from", which `Project` replaces by one of the others: the name in that file, and the file that it may be instead.
    name: str = ""
    inside: Module | None = None


OTHER = Thing("other")
ANY = Thing("file", None, True)


@dataclass
class Change:
    at: ast.AST
    # Whether it can reach every file that runs with it.
    everywhere: bool


def attribute(n: ast.AST, name: str) -> bool:
    return isinstance(n, ast.Attribute) and n.attr == name


class Reader:
    def __init__(self, m: Module) -> None:
        self.m = m
        # Other names for things, wherever they are given.
        self.also: dict[str, list[ast.expr]] = {}
        for n in ast.walk(m.tree):
            if isinstance(n, ast.Assign):
                for t in n.targets:
                    if isinstance(t, ast.Name):
                        self.also.setdefault(t.id, []).append(n.value)
            elif isinstance(n, (ast.AnnAssign, ast.NamedExpr)) and isinstance(n.target, ast.Name) and n.value:
                self.also.setdefault(n.target.id, []).append(n.value)

    def things(self, x: ast.expr, depth: int = 0) -> list[Thing]:
        """What this may be, if that matters."""
        if depth > 8:
            return [OTHER]
        match x:
            case ast.Name(id=name):
                found = list(self.m.things.get(name, []))
                for y in self.also.get(name, []):
                    found += self.things(y, depth + 1)
                return found or [OTHER]
            case ast.Attribute(value=ast.Name(id="sys"), attr="modules"):
                return [Thing("names", None, True)]
            case ast.Attribute(value=inner, attr=attr):
                out = []
                for t in self.things(inner, depth + 1):
                    if attr == "__dict__" and t.kind in ("file", "class"):
                        out.append(Thing("names", t.file, t.any))
                    elif attr == "__globals__":
                        out.append(ANY_NAMES)
                    elif attr == "__path__" and t.kind == "file":
                        out.append(ANY_NAMES)
                    elif t.kind == "file":
                        out.append(part(t, attr))
                    else:
                        out.append(OTHER)
                return out
            case ast.Subscript(value=inner):
                # `sys.modules[name]` is a file.
                return [ANY if t.kind == "names" and t.any else OTHER for t in self.things(inner, depth + 1)]
            case ast.Call(func=ast.Name(id="vars"), args=[inner]):
                return [Thing("names", t.file, t.any) if t.kind in ("file", "class") else OTHER for t in self.things(inner, depth + 1)]
            case ast.Call(func=f) if (isinstance(f, ast.Name) and f.id in ("import_module", "__import__")) or attribute(f, "import_module"):
                return [ANY]
            case ast.Call(func=ast.Attribute(value=inner, attr="get" | "copy" | "setdefault" | "pop")) if inner is not x:
                return [ANY if t.kind == "names" and t.any and x.func.attr != "copy" else OTHER for t in self.things(inner, depth + 1)]  # type: ignore[attr-defined]
            case ast.IfExp(body=a, orelse=b):
                return self.things(a, depth + 1) + self.things(b, depth + 1)
        return [OTHER]

    def sets(self, x: ast.expr, name: str | None, at: ast.AST) -> Iterator[Change]:
        """Something gives `x.name` a value, where the name may not be known."""
        for t in self.things(x):
            if t.kind == "file":
                if t.any or t.file is None:
                    yield Change(at, True)
                elif name is None or not plain(t.file, name):
                    yield Change(at, False)
            elif t.kind == "class" and name not in HARMLESS:
                yield Change(at, False)
            elif name in CODE or (name and name.startswith("__") and name.endswith("__") and name not in HARMLESS):
                # A new `__eq__`, on something that may be a class of any file.
                yield Change(at, True)

    def puts(self, x: ast.expr, key: ast.expr | None, at: ast.AST) -> Iterator[Change]:
        """Something changes what is in `x`, which matters if those are the names of a file."""
        name = key.value if isinstance(key, ast.Constant) and isinstance(key.value, str) else None
        for t in self.things(x):
            if t.kind == "names" and (t.any or t.file is None or name is None or not plain(t.file, name)):
                yield Change(at, t.any or t.file is None)

    def changes(self) -> Iterator[Change]:
        for n in ast.walk(self.m.tree):
            if isinstance(n, ast.Attribute) and not isinstance(n.ctx, ast.Load):
                yield from self.sets(n.value, n.attr, n)
            elif isinstance(n, ast.Subscript) and not isinstance(n.ctx, ast.Load):
                yield from self.puts(n.value, n.slice, n)
            elif isinstance(n, ast.AugAssign):
                yield from self.puts(n.target, None, n)
            elif isinstance(n, ast.Call):
                f = n.func
                if isinstance(f, ast.Name) and f.id == "exec":
                    yield Change(n, True)
                elif isinstance(f, ast.Name) and f.id in ("setattr", "delattr") and n.args:
                    given = n.args[1] if len(n.args) > 1 else None
                    yield from self.sets(n.args[0], given.value if isinstance(given, ast.Constant) and isinstance(given.value, str) else None, n)
                elif isinstance(f, ast.Attribute) and f.attr in ("__setattr__", "__delattr__"):
                    yield from self.sets(f.value, None, n)
                elif isinstance(f, ast.Attribute) and f.attr in MUTATORS:
                    yield from self.puts(f.value, n.args[0] if f.attr in ("pop", "setdefault", "__setitem__", "__delitem__") and n.args else None, n)


ANY_NAMES = Thing("names", None, True)


def part(t: Thing, name: str) -> Thing:
    """`file.name`."""
    m = t.file
    if t.any or m is None:
        return Thing("file", None, t.any)
    if found := m.things.get(name):
        return found[0]
    for s in m.tree.body:
        if isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef)) and s.name == name:
            return Thing("function", m)
        if isinstance(s, ast.ClassDef) and s.name == name:
            # Other classes cannot be used by checked functions.
            return Thing("class", m) if s.decorator_list else OTHER
    # A variable, or a file of a package.
    return OTHER if m.bound[name] else Thing("file", None)


def plain(m: Module, name: str) -> bool:
    """Whether this is a variable of a file, which checked functions cannot use, and no new name for a builtin."""
    return m.bound[name] > 0 and not hasattr(builtins, name) and name not in m.things and name not in m.imports and name != "__path__" and part(Thing("file", m), name) is OTHER and not any(isinstance(s, ast.ClassDef) and s.name == name for s in m.tree.body)


def moves_files(tree: ast.Module) -> bool:
    """Whether the `__init__.py` of a package says that its files are somewhere else."""
    def own(x: ast.AST) -> bool:
        return isinstance(x, ast.Name) and x.id == "__path__"

    for n in ast.walk(tree):
        if own(n) and not isinstance(n.ctx, ast.Load):  # type: ignore[attr-defined]
            return True
        if isinstance(n, ast.Subscript) and own(n.value) and not isinstance(n.ctx, ast.Load):
            return True
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and own(n.func.value) and n.func.attr in MUTATORS:
            return True
        if isinstance(n, (ast.Assign, ast.NamedExpr)) and own(n.value):
            return True
        if isinstance(n, ast.Call) and "extend_path" in (getattr(n.func, "id", ""), getattr(n.func, "attr", "")):
            return True
    return False
