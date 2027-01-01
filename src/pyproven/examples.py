"""Writes counterexamples down as tests, which fail until the function does what its contract says."""

from __future__ import annotations

import ast
import re
from pathlib import Path

from .module import Failure, Module, Report
from .types import by_identity

FIRST = '"""Counterexamples found by pyproven. `pyproven check --tests` writes this file again each time."""'
# What a run shows as well. An invariant or a measure can be wrong without the function doing anything wrong.
SHOWN = {"ensures", "raises", "division", "index", "key", "none", "assert", "requires", "return"}


def usable(f: Failure) -> bool:
    return f.kind in SHOWN and f.reason == "false" and not f.abstract and not any("?" == v or "…" in v for v in f.example.values())


def module_name(m: Module) -> str:
    assert m.path
    return ".".join(m.path.relative_to(m.project.outside(m.path)).with_suffix("").parts).removesuffix(".__init__")


class Renamed(ast.NodeTransformer):
    """Classes as this file calls them."""

    def __init__(self, m: Module) -> None:
        self.names = {t.name: n for n, t in sorted(m.records.items(), reverse=True)}
        self.used: set[str] = set()
        self.missing = False

    def visit_Call(self, n: ast.Call) -> ast.AST:
        self.generic_visit(n)
        if isinstance(n.func, ast.Name) and n.func.id not in ("float", "set"):
            name = self.names.get(n.func.id)
            if name is None:
                self.missing = True
                return n
            self.used.add(name.split(".")[0])
            n.func = ast.parse(name, mode="eval").body
        return n


def tests(m: Module, reports: list[Report], taken: set[str]) -> tuple[set[str], list[str]]:
    """The names to import from this file, and a test for each input that breaks one of its functions."""
    names: set[str] = set()
    out = []
    for r in reports:
        f = m.functions.get(r.name)
        if r.status != "not proved" or not f or f.home is not m:
            continue
        # An object of a class with its own `__init__` cannot be written down.
        making = r.name.endswith(".__init__")
        # What is promised of a returned function cannot be tried for every value.
        if " in " in r.name or f.ret.kind == "call" or any(by_identity(t) for t in list(f.params.values())[making:]):
            continue
        what = r.name.removesuffix(".__init__")
        seen: set[str] = set()
        for failure in filter(usable, r.failures):
            renamed = Renamed(m)
            values = {k: ast.unparse(renamed.visit(ast.parse(v, mode="eval"))) for k, v in failure.example.items()}
            only = {p.arg for p in f.node.args.posonlyargs}
            call = ", ".join([what, *[v if k in only else f"{k}={v}" for k, v in values.items()]])
            if what.endswith(".__exit__"):
                # Python gives it three more, which are None if there is no error.
                call = ", ".join([what, *values.values(), "None", "None", "None"])
            if call in seen or renamed.missing:
                continue
            seen.add(call)
            names |= {r.name.split(".")[0], *renamed.used}
            test = base = f"test_{what.replace('.', '_')}"
            n = 1
            while test in taken:
                n += 1
                test = f"{base}_{n}"
            taken.add(test)
            # It could end the text it is put in.
            why = re.sub(r"\s+", " ", f"{failure.kind}: {failure.text}").replace("\\", "/").replace('"', "'")
            out.append(f'def {test}() -> None:\n    """{why} (line {failure.line})"""\n    holds({call})\n')
    return names, out


def written(found: list[tuple[Module, list[Report]]]) -> str | None:
    """A whole file of tests, or None if there is nothing to show."""
    taken: set[str] = set()
    lines, bodies = [], []
    known: dict[str, str] = {}
    for m, reports in found:
        if not m.path:
            continue
        names, some = tests(m, reports, taken)
        for n in sorted(names):
            if known.setdefault(n, module_name(m)) != module_name(m):
                # The same name in two files: this one is reached through its file instead.
                alias = f"{module_name(m).replace('.', '_')}_{n}"
                some = [re.sub(rf"(?<![\w.'\"]){n}(?=[,(.)])", alias, x) if f"holds({n}," in x or f"holds({n})" in x or f"{n}(" in x else x for x in some]
                lines.append(f"from {module_name(m)} import {n} as {alias}")
            else:
                lines.append(f"from {module_name(m)} import {n}")
        bodies += some
    if not bodies:
        return None
    return "\n".join([FIRST, "", *sorted(set(lines)), "", "from pyproven.runtime import holds", "", ""]) + "\n" + "\n\n".join(bodies)


def write(path: Path, found: list[tuple[Module, list[Report]]]) -> int:
    """How many tests were written. Raises a ValueError rather than replace a file that is not from here."""
    if path.exists() and not path.read_text(encoding="utf-8").startswith(FIRST):
        raise ValueError(f"{path} was not written by pyproven, so it is left alone; name another file")
    text = written(found)
    if text is None:
        return 0
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return text.count("\n    holds(")
