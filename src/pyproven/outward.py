"""Finds code that changes what is in other files, such as `lib.total = other`.

First `settle` works out what each name in each file can stand for, as far as that matters: files, functions, classes.
Then `changes` lists what a file gives another value. Reading something is never a reason to refuse, and neither is
setting a plain variable, as in `config.DEBUG = True`: checked functions cannot use those. Not every way can be seen.
"""

from __future__ import annotations

import ast
import builtins
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .module import Module

# Setting these on anything makes no difference to what checked functions do with it.
HARMLESS = {
    "__name__", "__qualname__", "__module__", "__doc__", "__wrapped__", "__dict__", "__cause__", "__context__", "__suppress_context__", "__traceback__",
    "__signature__", "__text_signature__", "__notes__", "__annotations__", "__test__", "__repr__", "__str__", "__hash__",
}  # fmt: skip
CODE = {"__code__", "__defaults__", "__kwdefaults__"}
# What making, reading and comparing the objects of a class goes through.
METHODS = {"__eq__", "__ne__", "__init__", "__new__", "__post_init__", "__call__", "__getattribute__", "__getattr__", "__setattr__", "__get__", "__class__", "__bases__", "__bool__", "__len__"}
MUTATORS = {"update", "insert", "append", "extend", "pop", "popitem", "setdefault", "clear", "remove", "reverse", "sort", "__setitem__", "__delitem__", "__ior__"}
# What can be given the `__path__` of a package without changing it.
READERS = {"iter_modules", "walk_packages", "list", "tuple", "sorted", "set", "str", "repr", "print", "len", "iter", "enumerate"}


@dataclass(frozen=True)
class Thing:
    """What an expression can stand for: a "file", all "names" of a file as a dict, a "path", a "class" or a "function"."""

    kind: str
    # Not known for a file that could be any.
    file: Module | None = None
    # Whether this may be any file at all, or what every file shares.
    any: bool = False
    # For a "from": the name in that file, and the file that it may be instead.
    name: str = ""
    inside: Module | None = None


ANY, ANY_NAMES, SYS, PATH = Thing("file", None, True), Thing("names", None, True), Thing("sys"), Thing("path", None, True)


@dataclass(frozen=True)
class Change:
    at: ast.AST
    # The file that it is made to. None if it can reach every file that runs with it.
    target: Module | None
    # If it can only matter to one class in that file, which has no decorator.
    only: str = ""


def called(n: ast.Call) -> str:
    return getattr(n.func, "id", "") or getattr(n.func, "attr", "")


def assigned(target: ast.expr, value: ast.expr) -> Iterator[tuple[str, ast.expr]]:
    if isinstance(target, ast.Name):
        yield target.id, value
    elif isinstance(target, (ast.Tuple, ast.List)) and isinstance(value, (ast.Tuple, ast.List)) and len(target.elts) == len(value.elts):
        for t, v in zip(target.elts, value.elts):
            yield from assigned(t, v)


def can_matter(x: ast.expr) -> bool:
    """Whether this can stand for a file or something in one. Leaves out most of what a file assigns."""
    match x:
        case ast.Name():
            return True
        case ast.Attribute(value=y) | ast.Subscript(value=y) | ast.NamedExpr(value=y):
            return can_matter(y)
        case ast.IfExp(body=a, orelse=b):
            return can_matter(a) or can_matter(b)
        case ast.BoolOp(values=vs):
            return any(map(can_matter, vs))
        case ast.Call(func=ast.Attribute(value=y, attr="get" | "setdefault" | "pop")):
            return can_matter(y)
        case ast.Call():
            return called(x) in ("vars", "getattr", "import_module", "__import__")
    return False


def aliases(tree: ast.Module) -> list[tuple[str, ast.expr]]:
    """Other names for things, wherever in the file they are given."""
    out: list[tuple[str, ast.expr]] = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Assign):
            for t in n.targets:
                out += assigned(t, n.value)
        elif isinstance(n, (ast.AnnAssign, ast.NamedExpr)) and n.value:
            out += assigned(n.target, n.value)
        elif isinstance(n, (ast.For, ast.comprehension)) and isinstance(n.iter, (ast.Tuple, ast.List)):
            for x in n.iter.elts:
                out += assigned(n.target, x)
    return [(n, x) for n, x in out if can_matter(x)]


def settle(modules: Iterable[Module]) -> None:
    """Fills in `means`. One file can depend on another and the other way round, so this goes on until nothing is added."""
    todo = dict.fromkeys(modules)
    for m in todo:
        m.means, m.readers = {}, set()
    given = {m: aliases(m.tree) for m in todo}
    while todo:
        m = next(iter(todo))
        del todo[m]
        first = {n: set(s) for n, s in m.means.items()}
        for name, ts in m.things.items():
            for t in ts:
                found = {t}
                if t.kind == "from":
                    found = part(Thing("file", t.file), t.name, m)
                    if Thing("file", None) in found and t.inside:
                        found = found - {Thing("file", None)} | {Thing("file", t.inside)}
                m.means.setdefault(name, set()).update(found)
        more = True
        while more:
            more = False
            for name, x in given[m]:
                known = m.means.get(name, set())
                if new := things(m, x) - known:
                    m.means[name] = known | new
                    more = True
        if {n: s for n, s in m.means.items() if s} != {n: s for n, s in first.items() if s}:
            todo |= dict.fromkeys(sorted(m.readers, key=lambda r: str(r.path)))


def things(m: Module, x: ast.expr) -> set[Thing]:
    """What this may be. Empty if it does not matter."""
    match x:
        case ast.Name(id="__builtins__"):
            return {ANY, ANY_NAMES}
        case ast.Name(id=name):
            return m.means.get(name, set())
        case ast.NamedExpr(value=y):
            return things(m, y)
        case ast.IfExp(body=a, orelse=b):
            return things(m, a) | things(m, b)
        case ast.BoolOp(values=vs):
            return {t for v in vs for t in things(m, v)}
        case ast.Attribute(attr="__globals__"):
            return {ANY_NAMES}
        case ast.Attribute(value=y, attr=attr):
            out: set[Thing] = set()
            for t in things(m, y):
                if t.kind == "sys" and attr == "modules":
                    out.add(ANY_NAMES)
                elif attr == "__dict__" and t.kind in ("file", "class"):
                    out.add(Thing("names", t.file, t.any))
                elif attr == "__path__" and t.kind == "file":
                    out.add(PATH)
                elif t.kind == "function" and attr in CODE:
                    out.add(Thing("code", t.file))
                elif t.kind == "file":
                    out |= part(t, attr, m)
            return out
        case ast.Subscript(value=y, slice=key):
            # `sys.modules[name]` is a file.
            itself = isinstance(key, ast.Name) and key.id == "__name__"
            return {Thing("file", m) if itself else ANY for t in things(m, y) if t.kind == "names" and t.any}
        case ast.Call(func=ast.Attribute(value=y, attr="get" | "setdefault" | "pop")):
            return {ANY for t in things(m, y) if t.kind == "names" and t.any}
        case ast.Call(args=[y, *_]) if called(x) == "vars":
            return {Thing("names", t.file, t.any) for t in things(m, y) if t.kind in ("file", "class")}
        case ast.Call(func=ast.Name(id="getattr"), args=[y, key, *_]):
            if isinstance(key, ast.Constant) and isinstance(key.value, str):
                return things(m, ast.Attribute(y, key.value, ast.Load()))
            return {ANY for t in things(m, y) if t.kind == "file"}
        case ast.Call() if called(x) in ("import_module", "__import__"):
            return {ANY}
    return set()


def part(t: Thing, name: str, reader: Module) -> set[Thing]:
    """`file.name`, as another file sees it, which has to look again when more is known about this one."""
    m = t.file
    if t.any or m is None:
        return {Thing("file", None, t.any)}
    m.readers.add(reader)
    out = set(m.means.get(name, ()))
    if name in m.inside:
        out.add(Thing("file", m.project.child(m, name)))
    if name in m.defined:
        out.add(Thing(m.defined[name], m, name=name if m.defined[name] == "plain" else ""))
    if m.star and not out and name not in m.bound:
        out.add(Thing("file", None))
    return out


def plain(m: Module, name: str) -> bool:
    """Whether checked functions cannot notice what a file has under this name."""
    if name.startswith("__") and name.endswith("__"):
        return name not in ("__path__", "__getattr__", "__builtins__", "__class__", "__dict__")
    return not (hasattr(builtins, name) or name in m.contracts or name in m.imports or name in m.inside or name in m.defined or m.means.get(name) or m.star)


def changes(m: Module) -> Iterator[Change]:
    def sets(x: ast.expr, name: str | None, at: ast.AST) -> Iterator[Change]:
        """Something gives `x.name` a value, where the name may not be known."""
        found = things(m, x)
        for t in found:
            if t.kind == "file" and (t.file is None or name is None or not plain(t.file, name)):
                yield Change(at, t.file)
            elif t.kind == "class" and name not in HARMLESS:
                yield Change(at, t.file)
            elif t.kind == "plain" and name not in HARMLESS:
                yield Change(at, t.file, t.name)
            elif t.kind == "function" and (name is None or name in CODE):
                yield Change(at, t.file)
            elif t.kind == "sys" and name == "modules":
                yield Change(at, None)
        if not found and name in CODE | METHODS and not (isinstance(x, ast.Name) and x.id == "self"):
            # A new `__eq__`, on something that may be a class of any file.
            yield Change(at, None)

    def puts(x: ast.expr, key: ast.expr | None, at: ast.AST) -> Iterator[Change]:
        """Something changes what is in `x`, which matters if those are the names of a file."""
        name = key.value if isinstance(key, ast.Constant) and isinstance(key.value, str) else None
        found = things(m, x)
        if not found and isinstance(x, ast.Attribute) and x.attr in CODE:
            yield Change(at, None)
        for t in found:
            if t.kind in ("path", "code") or (t.kind == "names" and (t.file is None or name is None or not plain(t.file, name))):
                yield Change(at, t.file)

    for n in ast.walk(m.tree):
        if isinstance(n, ast.Attribute) and not isinstance(n.ctx, ast.Load):
            yield from sets(n.value, n.attr, n)
        elif isinstance(n, ast.Subscript) and not isinstance(n.ctx, ast.Load):
            yield from puts(n.value, n.slice, n)
        elif isinstance(n, ast.AugAssign):
            yield from puts(n.target, None, n)
        elif isinstance(n, ast.Call):
            f = n.func
            if isinstance(f, ast.Name) and f.id == "exec":
                yield Change(n, None)
            elif isinstance(f, ast.Name) and f.id in ("setattr", "delattr") and n.args:
                given = n.args[1] if len(n.args) > 1 else None
                yield from sets(n.args[0], given.value if isinstance(given, ast.Constant) and isinstance(given.value, str) else None, n)
            elif isinstance(f, ast.Attribute) and f.attr in ("__setattr__", "__delattr__"):
                for x in (f.value, *n.args[:1]):
                    yield from sets(x, None, n)
            elif isinstance(f, ast.Attribute) and f.attr in MUTATORS:
                yield from puts(f.value, n.args[0] if f.attr in ("pop", "setdefault", "__setitem__", "__delitem__") and n.args else None, n)
            if called(n) not in READERS:
                for x in [*n.args, *[k.value for k in n.keywords]]:
                    if any(t.kind == "path" for t in things(m, x)):
                        yield Change(n, None)


def moves_files(tree: ast.Module) -> bool:
    """Whether the `__init__.py` of a package may say that its files are somewhere else."""
    fine: set[int] = set()
    for n in ast.walk(tree):
        # Looking at it, or at one part of it.
        if isinstance(n, ast.Subscript) and isinstance(n.ctx, ast.Load):
            fine.add(id(n.value))
        elif isinstance(n, ast.Call) and called(n) in READERS:
            fine |= {id(x) for x in [*n.args, *[k.value for k in n.keywords]]}
        elif isinstance(n, (ast.For, ast.comprehension)):
            fine.add(id(n.iter))
        elif isinstance(n, ast.Compare):
            fine |= {id(x) for x in [n.left, *n.comparators]}
    return any(isinstance(n, ast.Name) and n.id == "__path__" and id(n) not in fine for n in ast.walk(tree))
