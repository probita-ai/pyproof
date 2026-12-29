"""Finds the files that a file imports from, so that functions and classes can be used across files.

Python looks for modules in places that depend on how a program is started, which cannot be known here. So a name is only
followed if a single file in the project fits it. Otherwise it stays unknown, and using it is refused.
"""

from __future__ import annotations

import ast
import os
import sys
from functools import lru_cache
from pathlib import Path
from typing import TYPE_CHECKING

from .module import Function, Module

if TYPE_CHECKING:
    from .verify import Run

TOP = {".git", "pyproject.toml", "setup.py", "setup.cfg"}


class Files:
    """The files on disk. Names are compared exactly, as Python does, also where the disk ignores case."""

    # Nothing above this folder belongs to the project.
    top: Path | None = None

    def __init__(self) -> None:
        self.listed: dict[Path, frozenset[str]] = {}
        self.known: dict[Path, bytes] = {}

    def names(self, folder: Path) -> frozenset[str]:
        if folder not in self.listed:
            self.listed[folder] = self.list(folder)
        return self.listed[folder]

    def read(self, path: Path) -> bytes:
        if path not in self.known:
            self.known[path] = self.fetch(path)
        return self.known[path]

    def list(self, folder: Path) -> frozenset[str]:
        try:
            return frozenset(os.listdir(folder))
        except OSError:
            return frozenset()

    def fetch(self, path: Path) -> bytes:
        return path.read_bytes()


class Project:
    """Files that are checked together. Call `add` for each of them, then `link` once."""

    def __init__(self, files: Files | None = None) -> None:
        self.files = files or Files()
        self.modules: dict[Path, Module | Exception] = {}
        self.everything: list[Module] = []
        # Filled in by the verifier.
        self.makes_new: dict[Function, bool] = {}
        self.runs: dict[Function, Run] = {}
        # Which file imports from which, and the folder that the import started from if it was not a relative one.
        self.edges: list[tuple[Module, Module, Path | None]] = []
        self.twice: set[Module] = set()

    def add(self, path: Path | None, source: str | bytes | None = None, library: bool = False) -> Module:
        """Read a file and those it imports from. Raises what Python or `Module` has to say about the file itself."""
        path = Path(os.path.abspath(path)) if path else None
        known = self.modules.get(path) if path else None
        if known is None:
            try:
                assert path or source is not None
                known = Module(source if source is not None else self.files.read(path or Path()), self, path, library)
            except (OSError, SyntaxError, ValueError, RecursionError) as e:
                known = e
            if path:
                self.modules[path] = known
            if isinstance(known, Module):
                self.everything.append(known)
                self.follow(known)
        if isinstance(known, Exception):
            raise known
        return known

    def follow(self, first: Module) -> None:
        """Without recursion, since a chain of imports can be long."""
        todo = [first]
        while todo:
            m = todo.pop()
            for s in ast.walk(m.tree):
                if isinstance(s, ast.Import):
                    for a in s.names:
                        if m.path and self.is_ours(m.path, a.name.split(".")):
                            m.ours.add(a.asname or a.name.split(".")[0])
                if not isinstance(s, ast.ImportFrom) or (not s.level and s.module in ("pyproven", "__future__")):
                    continue
                found = self.locate(m, s)
                if m.path and (isinstance(found, tuple) or (not s.level and self.is_ours(m.path, (s.module or "").split("."))) or s.level):
                    m.ours |= {a.asname or a.name for a in s.names}
                # An import somewhere else may not have run, so what it gives a name is not certain.
                if s not in m.tree.body:
                    continue
                target: Module | str
                if isinstance(found, tuple):
                    path, base = found
                    if path not in self.modules:
                        try:
                            other = Module(self.files.read(path), self, path)
                            self.modules[path] = other
                            self.everything.append(other)
                            todo.append(other)
                        except (OSError, SyntaxError, ValueError, RecursionError) as e:
                            self.modules[path] = e
                    known = self.modules[path]
                    target = known if isinstance(known, Module) else f"{path.name} cannot be read: {known}"
                    if isinstance(target, Module):
                        self.edges.append((m, target, base))
                else:
                    target = found
                for a in s.names:
                    m.imports[a.asname or a.name] = (target, a.name)

    def folders(self, path: Path) -> list[Path]:
        """Where the imports of a file may start from: its own folder, those above it in the project, and `src`."""
        above = [path.parent, *path.parent.parents]
        end = next((i for i, d in enumerate(above) if self.files.names(d) & TOP), None)
        for top in (self.files.top, Path.cwd()):
            if end is None and top in above:
                end = above.index(top)
        if end is None:
            end = above.index(self.outside(path))
        found = above[: end + 1]
        return list(dict.fromkeys([*found, found[-1] / "src"]))

    def outside(self, path: Path) -> Path:
        """The folder that holds the package that a file is in."""
        folder = path.parent
        while "__init__.py" in self.files.names(folder) and folder != folder.parent:
            folder = folder.parent
        return folder

    def at(self, base: Path, parts: list[str]) -> list[Path]:
        folder = base
        for p in parts[:-1]:
            if p not in self.files.names(folder):
                return []
            folder /= p
        if not parts:
            return [folder / "__init__.py"] if "__init__.py" in self.files.names(folder) else []
        names, last = self.files.names(folder), parts[-1]
        out = [folder / n for n in sorted(names) if n == f"{last}.py" or (n.startswith(f"{last}.") and n.endswith((".so", ".pyd")))]
        if last in names and "__init__.py" in self.files.names(folder / last):
            out.append(folder / last / "__init__.py")
        return out

    def is_ours(self, path: Path, parts: list[str]) -> bool:
        """Whether the first part of a name may be a file or folder of the project."""
        if parts[0] in sys.stdlib_module_names:
            return False
        return any(self.at(b, parts[:1]) or (parts[0] in self.files.names(b) and self.files.names(b / parts[0])) for b in self.folders(path))

    def locate(self, m: Module, s: ast.ImportFrom) -> tuple[Path, Path | None] | Module | str:
        """The one file that this can mean, with the folder it was found from, or why there is none."""
        name = "." * s.level + (s.module or "")
        parts = s.module.split(".") if s.module else []
        if not s.level and parts[0] == "pyproven":
            return standard(name) or f"{name} is not a part of pyproven with proved functions"
        if not s.level and parts[0] in sys.stdlib_module_names:
            return f"{name} belongs to Python and has no contracts"
        if m.path is None:
            return f"{name} is another file, and it is not known where this one is"
        if s.level:
            folder = m.path.parent
            for _ in range(s.level - 1):
                folder = folder.parent
            hits = [(p, None) for p in self.at(folder, parts)]
        else:
            hits = [(p, b) for b in self.folders(m.path) for p in self.at(b, parts)]
        if not hits:
            return f"there is no file for {name} in this project"
        if len(hits) > 1:
            return f"{name} could be {' or '.join(os.path.relpath(p, m.path.parent) for p, _ in hits[:3])}"
        return hits[0] if hits[0][0].suffix == ".py" else f"{name} is not written in Python"

    # ---- names ----

    def link(self) -> None:
        """Work out what the names in all files mean, now that the files are there."""
        self.twice = self.under_two_names()
        for m in self.everything:
            m.prepare()
        # A class can have fields of a class from another file, in any order.
        more = True
        while more:
            more = False
            for m in self.everything:
                for name in m.imports:
                    if name not in m.records and not isinstance(o := self.origin(m, name), str) and o[1] in o[0].records and not self.reaches(o[0], m):
                        m.records[name], m.defaults[name] = o[0].records[o[1]], o[0].defaults[o[1]]
                        more = True
                more |= m.read_classes()
        for m in self.everything:
            m.read_functions()
        for m in self.everything:
            for name in m.imports:
                if name in m.records:
                    continue
                o = self.origin(m, name)
                if isinstance(o, str):
                    m.unknown[name] = o
                    continue
                home, its = o
                where = home.path.name if home.path else "pyproven"
                f = home.functions.get(its)
                if home is m:
                    m.unknown[name] = "this file imports it from itself"
                elif f and f.home is home:
                    m.functions[name] = f
                elif its in home.reports:
                    m.unknown[name] = f"in {where}, line {home.reports[its].message_line}: {home.reports[its].message}"
                elif its in home.records:
                    m.unknown[name] = f"{where} also imports from this file, and then Python can have two classes with this name"
                else:
                    m.unknown[name] = f"`{its}` in {where} is not a function with a contract, or a frozen dataclass"

    def origin(self, m: Module, name: str) -> tuple[Module, str] | str:
        """The file that defines an imported name, and what it is called there."""
        seen = set()
        while name in m.imports:
            if (m, name) in seen:
                return "these files import it from each other"
            seen.add((m, name))
            if m.bound[name] != 1:
                return f"`{name}` is given another meaning in {m.path.name if m.path else 'this file'}"
            target, its = m.imports[name]
            if isinstance(target, str):
                return target
            where = target.path.name if target.path else "pyproven"
            if target in self.twice:
                return f"{where} is imported under two names in these files, which gives Python two copies of it"
            if target.star:
                return f"{where} uses `from ... import *`, which could replace any name in it"
            if target.patch:
                return f"{where} can change what a function or builtin does: {ast.unparse(target.patch)}"
            if target.path and target.path.name == "__init__.py" and self.at(target.path.parent, [its]):
                # Importing the file of that name later puts it in the place of the function, unless that was done already.
                inner = target.imports.get(its, ("", ""))[0]
                if not isinstance(inner, Module) or inner.path not in self.at(target.path.parent, [its]):
                    return f"`{its}` is also the name of a file in {target.path.parent.name}"
            m, name = target, its
        return m, name

    def reaches(self, start: Module, end: Module) -> bool:
        """Whether a file imports from another one, maybe through others."""
        seen, todo = {start}, [start]
        while todo:
            m = todo.pop()
            if m is end:
                return True
            for t, _ in m.imports.values():
                if isinstance(t, Module) and t not in seen:
                    seen.add(t)
                    todo.append(t)
        return False

    def under_two_names(self) -> set[Module]:
        """Files imported as `a.b` in one place and as `b` in another. Python runs those twice, and their classes differ."""
        bases: dict[Module, set[Path]] = {}
        for _, target, base in self.edges:
            if base:
                bases.setdefault(target, set()).add(base)
        # A relative import stays in the package that the file itself was imported in.
        for m, _, base in self.edges:
            if base is None and m not in bases and m.path:
                bases[m] = {self.outside(m.path)}
        more = True
        while more:
            more = False
            for m, target, base in self.edges:
                if base is None and not bases[m] <= bases.setdefault(target, set()):
                    bases[target] |= bases[m]
                    more = True
        return {m for m, b in bases.items() if len(b) > 1}


def load(source: str | bytes, path: Path | None = None, files: Files | None = None) -> Module:
    """One file, together with those it imports from."""
    project = Project(files)
    m = project.add(path, source)
    project.link()
    return m


@lru_cache(maxsize=None)
def standard(name: str) -> Module | None:
    """A module of proved functions that comes with pyproven. Its tests prove it, so callers only need the contracts."""
    file = Path(__file__).parent / "std" / f"{name.removeprefix('pyproven.std.')}.py"
    if not name.startswith("pyproven.std.") or name.count(".") != 2 or not file.is_file():
        return None
    project = Project()
    m = project.add(None, file.read_bytes(), library=True)
    project.link()
    return m
