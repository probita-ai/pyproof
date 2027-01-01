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

from .module import Function, Module, Report, Unsupported, refuse
from .outward import ANY, ANY_NAMES, SYS, Thing, settle
from .types import Type

if TYPE_CHECKING:
    from .ahead import Done
    from .verify import Run

TOP = {"pyproject.toml", "setup.py", "setup.cfg"}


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

    def real(self, path: Path) -> Path:
        """The file that a link stands for."""
        return Path(os.path.realpath(path))

    def fetch(self, path: Path) -> bytes:
        return path.read_bytes()


class Project:
    """Files that are checked together. Call `add` for each of them, then `link` once."""

    def __init__(self, files: Files | None = None) -> None:
        self.files = files or Files()
        self.modules: dict[Path, Module | Exception] = {}
        self.everything: list[Module] = []
        self.todo: list[Module] = []
        # Those that change something in a file.
        self.altering: list[Module] = []
        # Filled in by the verifier.
        self.makes_new: dict[Function, bool] = {}
        self.compares: dict[Function, bool] = {}
        self.touched: dict[Function, set[tuple[str, int]]] = {}
        # The methods of each class that have a contract, or why one cannot be used.
        self.methods: dict[tuple[str, str], dict[str, Function | str]] = {}
        self.runs: dict[Function, Run | Done] = {}
        # Which file imports from which, and the folder that the import started from if it was not a relative one.
        self.edges: list[tuple[Module, Module, Path | None]] = []
        # Filled in for all files at once.
        self.doubles: dict[Module, set[Module]] = {}
        self.origins: dict[tuple[Module, str], tuple[Module, str] | str] = {}
        self.closed: dict[Module, set[Module]] = {}
        # Asked for once for each import in each file.
        self.found: dict[tuple[Path, tuple[str, ...]], list[Path]] = {}
        self.above: dict[Path, list[Path]] = {}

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
        self.todo.append(first)
        while self.todo:
            m = self.todo.pop()
            if m.path:
                m.inside = {n for n in self.children(m.path) if n != "__init__"}
                self.run(m, self.packages(m.path, None))
            for s in ast.walk(m.tree):
                if isinstance(s, ast.Import):
                    self.whole_files(m, s)
                elif isinstance(s, ast.ImportFrom):
                    self.names_from(m, s)
                elif isinstance(s, ast.Call) and m.path and s.args and isinstance(a := s.args[0], ast.Constant) and isinstance(a.value, str) and a.value and "import_module" in (getattr(s.func, "id", ""), getattr(s.func, "attr", "")):
                    self.run(m, self.started(m.path, 0, [a.value.split(".")]))

    def whole_files(self, m: Module, s: ast.Import) -> None:
        for a in s.names:
            parts = a.name.split(".")
            if s in m.tree.body:
                m.whole.setdefault(a.asname or parts[0], []).append((parts, bool(a.asname)))
            if parts[0] in ("builtins", "__main__"):
                m.things.setdefault(a.asname or parts[0], []).append(ANY)
            elif a.name == "sys":
                m.things.setdefault(a.asname or "sys", []).append(SYS)
            elif m.path and self.is_ours(m.path, parts):
                self.run(m, self.started(m.path, 0, [parts]))
                # `import a.b` gives a name to `a`.
                m.things.setdefault(a.asname or parts[0], []).append(self.file(m, 0, parts if a.asname else parts[:1]))
                for i in range(len(parts) if s in m.tree.body else 0):
                    self.edge(m, self.locate(m, 0, parts[: i + 1]))

    def edge(self, m: Module, found: tuple[Path, Path | None] | Module | str) -> None:
        if isinstance(found, tuple) and isinstance(x := self.read(found[0]), Module):
            self.edges.append((m, x, found[1]))
            # The packages on the way get their names from the same import.
            self.edges += [(m, p, found[1]) for q in self.packages(*found) if isinstance(p := self.read(q), Module)]

    def names_from(self, m: Module, s: ast.ImportFrom) -> None:
        first = s.module.split(".") if s.module else []
        if not s.level and first[0] in ("pyproven", "__future__") and len(first) == 1:
            return
        if not s.level and first == ["sys"]:
            for a in s.names:
                if a.name == "modules":
                    m.things.setdefault(a.asname or a.name, []).append(ANY_NAMES)
        found = self.locate(m, s.level, first)
        ours = m.path and (s.level or self.is_ours(m.path, first))
        if m.path and ours:
            self.run(m, self.started(m.path, s.level, [first, *[[*first, a.name] for a in s.names]]))
        if not s.level and first[0] == "pyproven":
            for a in s.names:
                m.things.setdefault(a.asname or a.name, []).append(Thing("file", standard(f"{s.module}.{a.name}")) if isinstance(found, str) else Thing("function"))
        elif ours:
            for a in s.names:
                m.things.setdefault(a.asname or a.name, []).append(Thing("from", self.file(m, s.level, first).file, name=a.name, inside=self.file(m, s.level, [*first, a.name]).file))
        # An import somewhere else may not have run, so what it gives a name is not certain.
        if s not in m.tree.body:
            return
        target: Module | str
        if isinstance(found, tuple):
            path, base = found
            known = self.read(path)
            if m.path and (base is None or base in m.path.parent.parents):
                # `from .one import one` has already imported that file, so it does not take the place of `one` later.
                inside = path.relative_to(m.path.parent).parts[0].removesuffix(".py") if m.path.parent in path.parents else ""
                m.inside -= {a.asname or a.name for a in s.names} & {inside}
            target = known if isinstance(known, Module) else f"{path.name} cannot be read: {known}"
            self.edge(m, found)
        else:
            target = found
        for a in s.names:
            m.imports[a.asname or a.name] = (target, a.name)
            # It can also be a file in that package.
            inner = self.locate(m, s.level, [*first, a.name])
            self.edge(m, inner)
            if isinstance(inner, Module):
                m.imports[a.asname or a.name] = (inner, "")
            elif isinstance(inner, tuple) and not self.hits(m, s.level, first) and isinstance(x := self.read(inner[0]), Module):
                # A folder without `__init__.py` has nothing else in it.
                m.imports[a.asname or a.name] = (x, "")

    def file(self, m: Module, level: int, parts: list[str]) -> Thing:
        """The one file of the project with this name, or one that is not known."""
        hits = [p for b in self.starts(m.path or Path(), level) for p in self.at(b, parts)]
        known = self.read(hits[0]) if len(hits) == 1 and hits[0].suffix == ".py" else None
        return Thing("file", known if isinstance(known, Module) else None)

    def read(self, path: Path) -> Module | Exception:
        if path not in self.modules:
            try:
                m = Module(self.files.read(path), self, path)
                self.modules[path] = m
                self.everything.append(m)
                self.todo.append(m)
            except (OSError, SyntaxError, ValueError, RecursionError) as e:
                self.modules[path] = e
        return self.modules[path]

    def run(self, m: Module, paths: list[Path]) -> None:
        m.loads |= {x for p in paths if p.suffix == ".py" and isinstance(x := self.read(p), Module)}

    def children(self, path: Path) -> set[str]:
        """What importing files of a package can give another value in its `__init__.py`."""
        if path.name != "__init__.py":
            return set()
        names = self.files.names(path.parent)
        return {n.split(".")[0] for n in names if n.endswith((".py", ".so", ".pyd"))} | {n for n in names if "." not in n and self.files.names(path.parent / n) - {"__pycache__", ".DS_Store"} and n != "__pycache__"}

    def packages(self, path: Path, base: Path | None) -> list[Path]:
        """The `__init__.py` files that Python runs before this one."""
        out, folder = [], path.parent.parent if path.name == "__init__.py" else path.parent
        while folder != base and folder != folder.parent and (base or "__init__.py" in self.files.names(folder)):
            if "__init__.py" in self.files.names(folder):
                out.append(folder / "__init__.py")
            folder = folder.parent
        return out

    def starts(self, path: Path, level: int) -> list[Path]:
        above = [path.parent, *path.parent.parents]
        return [above[min(level, len(above)) - 1]] if level else self.folders(path)

    def started(self, path: Path, level: int, wanted: list[list[str]]) -> list[Path]:
        """Every file that importing these may run, with the `__init__.py` of each folder on the way."""
        return [p for w in wanted for b in self.starts(path, level) for i in range(1 if w else 0, len(w) + 1) for p in self.at(b, w[:i])]

    def running(self, m: Module) -> set[Module]:
        """This file, and all that run when it is imported."""
        if m not in self.closed:
            seen, todo = {m}, [m]
            while todo:
                more = todo.pop().loads - seen
                seen |= more
                todo += more
            self.closed[m] = seen
        return self.closed[m]

    def changed(self, m: Module, used: set[Module]) -> str | None:
        """Why something from the `used` files may be another thing by the time that a function in `m` uses it."""
        for x in self.altering:
            if x is not m and x in self.running(m):
                for c in x.changes:
                    if c.target is None or c.target.library or c.target in used:
                        return f"{x.path.name if x.path else ''}, which runs when this file is imported, can change what is in other files: {ast.unparse(c.at)}"
        for c in m.changes:
            if c.target and (c.target.library or c.target in used):
                return f"this file can change what is in {c.target.path.name if c.target.path else 'pyproven'}: {ast.unparse(c.at)}"
        return None

    def child(self, m: Module, name: str) -> Module | None:
        """The file with this name in a package, if it was read."""
        found = self.at(m.path.parent, [name]) if m.path else []
        known = self.modules.get(found[0]) if len(found) == 1 else None
        return known if isinstance(known, Module) else None

    def folders(self, path: Path) -> list[Path]:
        """Where the imports of a file may start from: its own folder, those above it in the project, and `src`."""
        if path not in self.above:
            self.above[path] = self.look_above(path)
        return self.above[path]

    def look_above(self, path: Path) -> list[Path]:
        above = [path.parent, *path.parent.parents]
        marked = [d for d in above if self.files.names(d) & TOP]
        # A project can be inside another one, and Python may start in either.
        repository = [d for d in above if ".git" in self.files.names(d)][:1]
        for top in (self.files.top, *repository, *marked[-1:], Path.cwd(), self.outside(path)):
            if top in above:
                break
        found = above[: above.index(top) + 1]
        # Python starts in the folder of the file itself, not in that of a link to it.
        real = self.files.real(path).parent
        linked = [] if real == self.files.real(path.parent) else [real]
        return list(dict.fromkeys([*found, *[d / "src" for d in found if d in marked or d == found[-1]], *linked]))

    def outside(self, path: Path) -> Path:
        """The folder that holds the package that a file is in."""
        folder = path.parent
        while "__init__.py" in self.files.names(folder) and folder != folder.parent:
            folder = folder.parent
        return folder

    def at(self, base: Path, parts: list[str]) -> list[Path]:
        key = base, tuple(parts)
        if key not in self.found:
            self.found[key] = self.look_at(base, parts)
        return self.found[key]

    def look_at(self, base: Path, parts: list[str]) -> list[Path]:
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

    def hits(self, m: Module, level: int, parts: list[str]) -> list[tuple[Path, Path | None]]:
        """Every file that this can mean, with the folder it was found from if it is not a relative import."""
        return [(p, None if level else b) for b in self.starts(m.path or Path(), level) for p in self.at(b, parts)]

    def locate(self, m: Module, level: int, parts: list[str]) -> tuple[Path, Path | None] | Module | str:
        """The one file that this can mean, with the folder it was found from, or why there is none."""
        name = "." * level + ".".join(parts)
        if not level and parts[0] == "pyproven":
            return standard(name) or f"{name} is not a part of pyproven with proved functions"
        if not level and parts[0] in sys.stdlib_module_names:
            return f"{name} belongs to Python and has no contracts"
        if m.path is None:
            return f"{name} is another file, and it is not known where this one is"
        hits = self.hits(m, level, parts)
        if not hits:
            return f"there is no file for {name} in this project"
        if len(hits) > 1:
            return f"{name} could be {' or '.join(os.path.relpath(p, m.path.parent) for p, _ in hits[:3])}"
        path, base = hits[0]
        if path.suffix != ".py":
            return f"{name} is not written in Python"
        for p in self.packages(path, base):
            package = self.read(p)
            if not isinstance(package, Module):
                return f"{os.path.relpath(p, m.path.parent)} cannot be read: {package}"
            if package.moves:
                return f"{os.path.relpath(p, m.path.parent)} can change where the files of its package are"
        return path, base

    # ---- names ----

    def link(self) -> None:
        """Work out what the names in all files mean, now that the files are there."""
        settle(self.everything)
        for m in self.everything:
            m.prepare()
        self.closed.clear()
        self.altering = sorted((m for m in self.everything if m.changes), key=lambda m: str(m.path))
        used = {m: [*m.imports, *m.dotted()] for m in self.everything}
        # A class can have fields of a class from another file, in any order.
        more = True
        while more:
            more = False
            for m in self.everything:
                for name in used[m]:
                    if name not in m.records and not isinstance(o := self.origin(m, name), str) and o[1] in o[0].records and not self.copies(m, o[0].records[o[1]]):
                        m.records[name], m.defaults[name] = o[0].records[o[1]], o[0].defaults[o[1]]
                        more = True
                more |= m.read_classes()
        for m in self.everything:
            m.read_functions()
        for m in self.everything:
            for name in used[m]:
                if name in m.records:
                    continue
                o = self.origin(m, name)
                if isinstance(o, str):
                    m.unknown[name] = o
                    continue
                home, its = o
                where = home.path.name if home.path else "pyproven"
                f = home.functions.get(its)
                if not its:
                    m.unknown[name] = f"it is all of {where}; write what to use from it, as in `{name}.total(...)`"
                elif "." in name and its in home.contracts:
                    # A contract that is not seen looks like one that was proved.
                    m.misplaced.append(Report(name, 1))
                    refuse(m.misplaced[-1], Unsupported(m.tree.body[0], f"import contracts by name, as in `from pyproven import {its}`"))
                    m.unknown[name] = "import contracts by name"
                elif home is m:
                    m.unknown[name] = "this file imports it from itself"
                elif f and f.home is home:
                    if why := next((w for t in [*f.params.values(), f.ret] if (w := self.copies(m, t))), None):
                        m.unknown[name] = why
                    else:
                        m.functions[name] = f
                elif its in home.reports:
                    m.unknown[name] = f"in {where}, line {home.reports[its].message_line}: {home.reports[its].message}"
                elif its in home.records:
                    m.unknown[name] = self.copies(m, home.records[its]) or f"`{its}` in {where} is not known here"
                else:
                    m.unknown[name] = f"`{its}` in {where} is not a function with a contract, or a frozen dataclass"

    def origin(self, m: Module, name: str) -> tuple[Module, str] | str:
        """The file that defines an imported name, or something in an imported file, and what it is called there."""
        if (m, name) not in self.origins:
            self.origins[m, name] = self.trace(m, name)
        return self.origins[m, name]

    def trace(self, start: Module, whole: str) -> tuple[Module, str] | str:
        name, *rest = whole.split(".")
        m, passed = start, set[Module]()
        seen = set()
        # Whether an import has made sure that a file with this name in a package is there.
        loaded = True
        while True:
            if (m, name, len(rest)) in seen:
                return "these files import it from each other"
            seen.add((m, name, len(rest)))
            file: Module | None = None
            itself = m.imports.get(name) == (m, name)
            if name in m.inside and (name in m.imports or name in m.whole or not m.given[name]):
                if m.given[name] and not (itself and m.given[name] == 1):
                    return f"`{name}` is also the name of a file or folder in {m.path.parent.name if m.path else 'a package'}"
                if not loaded and not m.given[name]:
                    return f"this file does not import `{name}` from {m.path.parent.name if m.path else 'its package'} itself, so it may not be there"
                where = m.path.name if m.path else ""
                if m.moves:
                    return f"{m.path.parent.name if m.path else ''}/{where} can change where the files of its package are"
                if m.given["__getattr__"]:
                    return f"`__getattr__` in {m.path.parent.name if m.path else ''}/{where} can give `{name}` another meaning"
                file = self.child(m, name)
                if not file:
                    return f"`{name}` in {m.path.parent.name if m.path else 'a package'} is not one file that can be read"
            elif name in m.imports:
                if m.bound[name] != 1:
                    return f"`{name}` is given another meaning in {m.path.name if m.path else 'this file'}"
                target, its = m.imports[name]
                if isinstance(target, str):
                    return target
                if its:
                    if why := self.unclear(start, target):
                        return why
                    m, name, loaded = target, its, True
                    passed.add(m)
                    continue
                file = target
            elif name in m.whole:
                ways = m.whole[name]
                if m.bound[name] != len(ways) or (len(ways) > 1 and any(alias for _, alias in ways)):
                    return f"`{name}` is given another meaning in {m.path.name if m.path else 'this file'}"
                parts, alias = ways[0]
                if not alias:
                    # `import shop.prices` and `import shop.models` both give a name to `shop`.
                    chain, best = [name, *rest], 1
                    for p, _ in ways:
                        n = next((i for i, (x, y) in enumerate(zip(p, chain)) if x != y), min(len(p), len(chain)))
                        best = max(best, n)
                    parts, rest = chain[:best], chain[best:]
                if why := self.apart(m, [p for p, _ in ways]):
                    return why
                if rest and m.path and not self.hits(m, 0, parts) and self.is_ours(m.path, parts):
                    return f"this file does not import `{'.'.join([*parts, rest[0]])}`"
                found = self.walk(start, m, parts, passed)
                if isinstance(found, str):
                    return found
                file = found
            if not file:
                break
            if why := self.unclear(start, file):
                return why
            passed.add(file)
            if not rest:
                m, name = file, ""
                break
            m, name, rest, loaded = file, rest[0], rest[1:], False
        if rest:
            return f"`{name}` in {m.path.name if m.path else 'pyproven'} is not a file"
        # Something that it uses in turn may have been changed too.
        if passed and (why := self.changed(start, passed | self.running(m))):
            return why
        return m, name

    def apart(self, m: Module, paths: list[list[str]]) -> str | None:
        """Python finds `shop` once, and then `shop.prices` in that. So all of them must be in one folder that imports start from."""
        if m.path is None or paths[0][0] == "pyproven" or paths[0][0] in sys.stdlib_module_names:
            return None
        for p in paths:
            if isinstance(why := self.locate(m, 0, p), str):
                return why
        found = {(base, file) for p in paths for i in range(1, len(p) + 1) for file, base in self.hits(m, 0, p[:i])}
        if len({base for base, _ in found}) > 1:
            return f"{paths[0][0]} could be found from {' or '.join(sorted(os.path.relpath(f, m.path.parent) for _, f in found)[:3])}"
        return None

    def walk(self, start: Module, m: Module, parts: list[str], passed: set[Module]) -> Module | str:
        """The file that `import shop.prices` means, if that is also what `shop.prices` stands for afterwards."""
        for i in range(1, len(parts) + 1):
            if i < len(parts) and parts[0] != "pyproven" and not self.hits(m, 0, parts[:i]) and m.path and parts[0] not in sys.stdlib_module_names:
                # A folder without `__init__.py`.
                continue
            found = self.locate(m, 0, parts[:i]) if parts[0] != "pyproven" else self.locate(m, 0, parts)
            if isinstance(found, (str, Module)):
                return found
            x = self.read(found[0])
            if not isinstance(x, Module):
                return f"{found[0].name} cannot be read: {x}"
            if i == len(parts):
                return x
            if why := self.unclear(start, x):
                return why
            passed.add(x)
            name = parts[i]
            if x.given[name] and (x.given["__getattr__"] or not (x.given[name] == 1 and x.imports.get(name) == (x, name))):
                return f"`{name}` is given another meaning in {parts[i - 1]}/__init__.py"
        raise AssertionError

    def unclear(self, start: Module, target: Module) -> str | None:
        """Why the names in a file may not be what they seem."""
        where = target.path.name if target.path else "pyproven"
        if target in self.doubled(start):
            return f"{where} is imported under two names in these files, which gives Python two copies of it"
        if target.star:
            return f"{where} uses `from ... import *`, which could replace any name in it"
        if target.patch:
            return f"{where} can change what a function or builtin does: {ast.unparse(target.patch)}"
        return None

    def copies(self, m: Module, t: Type) -> str | None:
        """Why Python can have two classes for one that is in this type, which are never equal, as this file sees it."""
        if t.kind in ("record", "object") and t.home:
            if m.path and t.home == str(m.path):
                # `python app.py` runs it under another name than `import app` in the other file does.
                return f"it uses `{t.name}` from this file, which Python loads again when that file imports it"
            if any(str(x.path) == t.home for x in self.doubled(m)):
                return f"it uses `{t.name}` from {Path(t.home).name}, which is imported under two names in these files"
        return next((why for x in t.args if (why := self.copies(m, x))), None)

    def doubled(self, m: Module) -> set[Module]:
        """The files that Python loads twice in some program that this one is a part of."""
        if not self.doubles:
            self.doubles = {x: set() for x in self.everything}
            done = set()
            users: dict[Module, set[Module]] = {x: set() for x in self.everything}
            for x in self.everything:
                for y in self.running(x):
                    users[y].add(x)
            # Where the imports of each package start from, in any program.
            known: dict[Path, set[Path]] = {}
            for _, x, base in self.edges:
                # A script that imports what is next to it says nothing about how others import a package.
                if base and x.path and self.outside(x.path).is_relative_to(base):
                    known.setdefault(self.outside(x.path), set()).add(base)
            # In a fixed order, since any file of a cycle can be the first.
            for x in sorted(self.everything, key=lambda m: str(m.path)):
                parts = frozenset(self.running(x))
                # A program starts with a file that nothing else imports, or that only those do which it imports itself.
                if users[x] <= parts and parts not in done:
                    done.add(parts)
                    outer = self.outside(x.path) if x.path else Path()
                    # Each of those is another program.
                    for base in known.get(outer, {outer}):
                        twice = self.under_two_names(parts, x, base)
                        for y in parts:
                            self.doubles[y] |= twice
        return self.doubles[m]

    def under_two_names(self, among: frozenset[Module], first: Module, start: Path) -> set[Module]:
        """Files imported as `a.b` in one place and as `b` in another. Python runs those twice, and their classes differ.

        The program starts with the `first` file, whose own package is found from the `start` folder.
        """
        bases: dict[Module, set[Path]] = {}
        edges = [e for e in self.edges if e[0] in among]
        for _, target, base in edges:
            if base:
                bases.setdefault(target, set()).add(base)
        bases.setdefault(first, {start})
        # A relative import stays in the package that the file itself was imported in.
        inside = [(m, target) for m, target, base in edges if base is None]
        while True:
            more = True
            while more:
                more = False
                for m, target in inside:
                    if m in bases and not bases[m] <= bases.setdefault(target, set()):
                        bases[target] |= bases[m]
                        more = True
            # Files that are only imported inside a function or the like.
            rest = next((m for m, _ in inside if not bases.get(m)), None)
            if not rest:
                break
            bases[rest] = {self.outside(rest.path or Path())}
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
