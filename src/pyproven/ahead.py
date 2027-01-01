"""Proves functions ahead of `prove`, in several processes, and remembers proofs from one run to the next.

What is remembered is kept in the user's own cache folder, never in the project: a file in a repository could claim that
something was proved.
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from concurrent.futures.process import BrokenProcessPool
from dataclasses import dataclass, fields
from functools import lru_cache
from importlib.metadata import version
from multiprocessing import get_context
from pathlib import Path

from .module import Function, Module, Report, dotted
from .project import Files, Project
from .verify import Run, compares, makes_new, touched, uses

DAYS = 60 * 24 * 60 * 60


@dataclass
class Done:
    """What is needed of a run that was made somewhere else."""

    calls: set[Function]
    passed: set[Function]
    loops_end: bool


# ---- proofs from earlier runs ----


@lru_cache(maxsize=None)
def tools() -> str:
    """The checker itself. With another one, everything is proved again."""
    h = hashlib.sha256(f"{version('z3-solver')} {sys.version_info[:2]}".encode())
    for p in sorted(Path(__file__).parent.rglob("*.py")):
        h.update(p.read_bytes())
    return h.hexdigest()


def names_in(*nodes: ast.AST) -> list[str]:
    return sorted({d for x in nodes for n in ast.walk(x) if isinstance(n, (ast.Name, ast.Attribute)) and (d := dotted(n))})


def signature(g: Function) -> list[object]:
    """What callers of a function rely on."""
    contract = [s for s in g.node.body if isinstance(s, ast.Expr) and s not in g.body]
    known = [g.waits, makes_new(g), bool(g.names) and compares(g), sorted(touched(g)), g.home.library]
    names = [x for x in names_in(g.node.args, *contract) if x not in g.home.functions]
    return [str(g.home.path), g.name, ast.dump(g.node.args), repr(list(g.params.items())), repr(g.ret), [ast.dump(s) for s in contract], known, meaning(g.home, names)]


def meaning(m: Module, names: list[str]) -> list[object]:
    """Everything that a proof can depend on through these names, as this file sees them."""
    out: list[object] = []
    for n in names:
        first = n.split(".")[0]
        if n in m.functions:
            out.append([n, signature(m.functions[n])])
        elif n in m.records:
            out.append([n, "class", repr(m.records[n]), [[k, ast.dump(v)] for k, v in m.defaults[n].items()]])
        elif n in m.unknown or n in m.reports:
            out.append([n, "unknown", m.unknown.get(n, "")])
        out.append([first, m.bound[first], first in m.contracts])
    return out


def fingerprint(f: Function) -> str:
    # The class of an object is not known here, so every method with one of the names counts.
    methods = [signature(g) for g in in_order(uses(f)) if "." in g.name]
    # What `super()` means in it.
    line = [[c.name, [ast.dump(d) for d in c.decorator_list], [getattr(s, "name", "") for s in c.body]] for c in f.home.line(f.params[next(iter(f.params))].name)] if f.where else []
    kind = [f.where, line, ast.dump(f.node), repr(list(f.params.items())), repr(f.ret), repr(f.names), meaning(f.home, names_in(f.node)), methods]
    return hashlib.sha256(json.dumps([tools(), kind]).encode("utf-8", "surrogatepass")).hexdigest()


def in_order(some: set[Function]) -> list[Function]:
    return sorted(some, key=lambda g: (str(g.home.path), g.name))


def called(f: Function) -> dict[str, Function]:
    """What a function can call, by a name that is the same in every run."""
    return {f"{g.home.path}:{g.name}": g for g in uses(f)}


def folder() -> Path:
    if given := os.environ.get("PYPROVEN_CACHE"):
        return Path(given)
    if sys.platform == "darwin":
        return Path.home() / "Library" / "Caches" / "pyproven"
    if sys.platform == "win32":
        return Path(os.environ.get("LOCALAPPDATA") or Path.home()) / "pyproven" / "Cache"
    return Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "pyproven"


class Memory:
    """Only proofs are kept. What was not proved is looked at again, and may work out with more time."""

    def __init__(self) -> None:
        self.at = folder()
        self.keys: dict[Function, str] = {}

    def recall(self, f: Function) -> Done | None:
        try:
            key = self.keys[f] = fingerprint(f)
            file = self.at / key[:2] / key
            known = json.loads(file.read_text())
            names = called(f)
            calls, passed = ({names[n] for n in known[k]} for k in ("calls", "passed"))
            goals, ends = int(known["goals"]), bool(known["ends"])
        except (OSError, ValueError, KeyError, TypeError, RecursionError):
            return None
        r = f.home.reports[f.name]
        r.goals = r.proved = goals
        try:
            os.utime(file)
        except OSError:
            pass
        return Done(calls, passed, ends)

    def keep(self, f: Function, run: Run | Done) -> None:
        r = f.home.reports[f.name]
        if r.status != "verified" or f not in self.keys:
            return
        names = {g: n for n, g in called(f).items()}
        file = self.at / self.keys[f][:2] / self.keys[f]
        try:
            file.parent.mkdir(parents=True, exist_ok=True)
            new = file.with_suffix(f".{os.getpid()}")
            new.write_text(json.dumps({"calls": sorted(names[g] for g in run.calls), "passed": sorted(names[g] for g in run.passed), "goals": r.goals, "ends": run.loops_end}))
            new.replace(file)
        except (OSError, KeyError):
            pass

    def tidy(self) -> None:
        """Forget what no run has asked for in two months."""
        try:
            for file in self.at.glob("??/*"):
                if time.time() - file.stat().st_mtime > DAYS:
                    file.unlink(missing_ok=True)
        except OSError:
            pass


# ---- several processes ----

HERE: list[Project] = []


def begin(files: Files, paths: list[Path]) -> None:
    """The same project once more, from what was read the first time."""
    project = Project(files)
    for p in paths:
        try:
            project.add(p)
        except (OSError, SyntaxError, ValueError, RecursionError):
            pass
    project.link()
    HERE[:] = [project]


Where = list[tuple[Path, str]]
Answer = tuple[Report, Where, Where, bool]


def one(path: Path, name: str, timeout: int) -> Answer | None:
    m = HERE[0].modules[path]
    if not isinstance(m, Module) or name not in m.functions:
        return None
    r = m.reports[name]
    run = Run(m.functions[name], r, timeout).go()
    calls, passed = ([(g.home.path, g.name) for g in some if g.home.path] for some in (run.calls, run.passed))
    return r, calls, passed, run.loops_end


def needed(modules: list[Module]) -> list[Function]:
    """The functions of these files, with those that they may rely on."""
    todo = [f for m in modules for f in m.functions.values() if f.home is m]
    seen = dict.fromkeys(todo)
    while todo:
        f = todo.pop()
        for g in in_order(uses(f)):
            if g not in seen and not g.home.library:
                seen[g] = None
                todo.append(g)
    return list(seen)


def processors() -> int:
    """One is left for everything else."""
    return min(8, max(1, (os.cpu_count() or 2) - 1))


def prove_ahead(modules: list[Module], timeout: int, jobs: int, memory: Memory | None, patience: float = 1.5) -> None:
    """Fills in `runs`, so that `prove` only has to put the results together."""
    if not modules:
        return
    project = modules[0].project
    todo = [f for f in needed(modules) if f not in project.runs]
    if memory:
        for f in todo:
            if done := memory.recall(f):
                project.runs[f] = done
        todo = [f for f in todo if f not in project.runs]
    new = list(todo)
    start = time.monotonic()
    # Most projects are done before other processes would have started.
    while todo and (jobs < 2 or len(todo) < 2 or time.monotonic() - start < patience):
        f = todo.pop(0)
        project.runs[f] = Run(f, f.home.reports[f.name], timeout).go()
    if todo:
        paths = [m.path for m in project.everything if m.path]
        try:
            with ProcessPoolExecutor(min(jobs, len(todo)), get_context("spawn"), begin, (project.files, paths)) as pool:
                waiting = {pool.submit(one, f.home.path or Path(), f.name, timeout): f for f in todo}
                for w in as_completed(waiting):
                    if answer := w.result():
                        take(project, waiting[w], *answer)
        except (BrokenProcessPool, OSError):
            # `prove` does what is left.
            pass
    if memory and new:
        for f in new:
            if f in project.runs:
                memory.keep(f, project.runs[f])
        memory.tidy()


def take(project: Project, f: Function, r: Report, calls: Where, passed: Where, loops_end: bool) -> None:
    def found(some: Where) -> set[Function]:
        return {m.functions[name] for path, name in some if isinstance(m := project.modules[path], Module)}

    mine = f.home.reports[f.name]
    for x in fields(Report):
        setattr(mine, x.name, getattr(r, x.name))
    project.runs[f] = Done(found(calls), found(passed), loops_end)
