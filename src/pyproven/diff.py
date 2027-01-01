"""Finds contracts that promise less, or ask for more, than they did at another git revision."""

from __future__ import annotations

import ast
from copy import deepcopy
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

from .module import Function, Module, Report, contract_call, dotted
from .project import Files, load
from .verify import check, compares, makes_new, prove, touched

NAMES = {"requires", "ensures", "modifies", "raises", "old"}
WORDS = {"requires": "it now needs more from its callers", "raises": "it may now raise an error where it did not", "ensures": "it no longer promises this", "assert": "it no longer raises this"}


@dataclass
class Finding:
    # "weaker" is certain. "review" could not be compared.
    kind: str
    message: str
    example: dict[str, str] = field(default_factory=dict)


@dataclass
class Change:
    name: str
    line: int
    findings: list[Finding] = field(default_factory=list)

    @property
    def status(self) -> str:
        return "weaker" if any(f.kind == "weaker" for f in self.findings) else "review" if self.findings else "ok"


def git(where: Path, *args: str) -> bytes:
    done = subprocess.run(["git", *args], cwd=where, capture_output=True)
    if done.returncode:
        raise ValueError(f"git: {done.stderr.decode(errors='replace').strip()}")
    return done.stdout


class Revision(Files):
    """The files of a repository as they were at a commit. The files on disk stay as they are."""

    def __init__(self, top: Path, commit: str, names: list[str]) -> None:
        super().__init__()
        self.top, self.commit = top, commit
        inside: dict[Path, set[str]] = {}
        for name in names:
            file = top / name
            while file != top:
                inside.setdefault(file.parent, set()).add(file.name)
                file = file.parent
        self.listed = {d: frozenset(n) for d, n in inside.items()}

    def list(self, folder: Path) -> frozenset[str]:
        return frozenset()

    def real(self, path: Path) -> Path:
        return path

    def fetch(self, path: Path) -> bytes:
        assert self.top
        try:
            return git(self.top, "show", f"{self.commit}:{path.relative_to(self.top).as_posix()}")
        except ValueError as e:
            raise OSError(str(e)) from None


def at_revision(paths: list[Path], ref: str) -> dict[Path, Revision]:
    """The Python files under these paths at a revision, each with the repository it was in."""
    out: dict[Path, Revision] = {}
    known: dict[tuple[Path, str], Revision] = {}
    for p in (p.resolve() for p in paths):
        where = p if p.is_dir() else p.parent
        while not where.exists():
            where = where.parent
        top = Path(git(where, "rev-parse", "--show-toplevel").decode().rstrip("\n")).resolve()
        # Resolved first, so that a value starting with a dash is never read as an option.
        commit = git(where, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}").decode().strip()
        names = git(top, "ls-tree", "-r", "-z", "--name-only", "--full-tree", commit).decode(errors="surrogateescape").split("\0")
        files = known.setdefault((top, commit), Revision(top, commit, [n for n in names if n]))
        for name in names:
            file = top / name
            if not name.endswith(".py") or not (file == p or p in file.parents):
                continue
            if any(x.startswith(".") for x in file.relative_to(p).parts):
                continue
            out[file] = files
        if not any(f == p or p in f.parents for f in out):
            # Nothing to compare is fine for new files, but not for a mistyped path.
            low = str(p).casefold()
            if not p.exists() or any(f"{str(top / n).casefold()}/".startswith(low + "/") for n in names if n.endswith(".py")):
                raise ValueError(f"no Python files at {p}, now or at {ref}; check the path and its letter case")
    return out


def plain(m: Module, reports: list[Report]) -> dict[str, Report]:
    """The functions at the top level. A method can have the same name as one of them."""
    return {r.name: r for r in reports if r.name in m.reports and m.reports[r.name].line == r.line}


def compare(before: bytes, now: bytes | None, timeout: int, path: Path | None = None) -> list[Change]:
    """What happened to each function that had a contract."""
    try:
        return changes(load(before, path), load(now if now is not None else b"", path), now or b"", timeout)
    except RecursionError:
        raise ValueError("this file is too deeply nested") from None


def changes(old: Module, new: Module, now: bytes, timeout: int) -> list[Change]:
    was, has = plain(old, prove(old, timeout)), plain(new, prove(new, timeout))
    out = []
    for name in sorted(was, key=lambda n: was[n].line):
        # Only `super()` reaches these, in the class itself.
        if " in " in name:
            continue
        c = Change(name, has[name].line if name in has else 1)
        out.append(c)
        if name not in has:
            c.findings.append(Finding("weaker", "the function or its contract is gone"))
            continue
        f, g = old.functions.get(name), new.functions.get(name)
        if not f or not g:
            why = was[name].message if not f else has[name].message
            c.findings.append(Finding("review", f"cannot compare: {why}"))
            continue
        if has[name].status != "verified":
            c.findings.append(Finding("review", f"it is {has[name].status} now, so its contract cannot be relied on"))
        if was[name].terminates and has[name].status == "verified" and not has[name].terminates:
            c.findings.append(Finding("weaker", "it is no longer proved that it always ends"))
        if makes_new(f) and not makes_new(g):
            c.findings.append(Finding("weaker", "what it returns may now be one of its arguments, or be shared with one"))
        if f.names and g.names and compares(g) and not compares(f):
            c.findings.append(Finding("weaker", "it now compares values of any type, so it cannot be used with floats any more"))
        c.findings += [Finding("weaker", f"it may now change `{x}`") for x in g.modifies if x not in f.modifies and x in f.params]
        if more := touched(g) - touched(f):
            fields = sorted(f"{n}.{g.params[n].fields[i]}" for n, i in more if n in f.modifies)
            c.findings += [Finding("weaker", f"it may now change `{x}`, which it left alone before") for x in fields]
        used = {r for r in {**old.records, **new.records} if old.records.get(r) != new.records.get(r) or old.defaults.get(r, {}).keys() != new.defaults.get(r, {}).keys() or any(ast.dump(v) != ast.dump(new.defaults[r][k]) for k, v in old.defaults.get(r, {}).items())}
        mentioned = {dotted(n) for n in ast.walk(f.node) if isinstance(n, (ast.Name, ast.Attribute))}
        if ast.unparse(f.node.args) != ast.unparse(g.node.args) or f.params != g.params or f.waits != g.waits or f.ret != g.ret or used & mentioned:
            c.findings.append(Finding("review", "its parameters, its result or a class it uses changed, so the contracts cannot be compared"))
            continue
        if not any(x.kind == "weaker" and "may now change" in x.message and "left alone" not in x.message for x in c.findings):
            c.findings += stand_in(now, new, f, g, timeout)
    return out


class Named(ast.NodeTransformer):
    """`Self` only means something in a class, so outside it is the class by its name."""

    def __init__(self, owner: ast.expr) -> None:
        self.owner = owner

    def visit_Name(self, n: ast.Name) -> ast.AST:
        return deepcopy(self.owner) if n.id == "Self" else n

    def visit_Constant(self, n: ast.Constant) -> ast.AST:
        # A type in quotes.
        return self.visit(ast.parse(n.value, mode="eval").body) if isinstance(n.value, str) and "Self" in n.value else n


def stand_in(source: bytes, new: Module, f: Function, g: Function, timeout: int) -> list[Finding]:
    """Proves that the new function can be used wherever the old one was: the old contract, with a call to the new function as its body."""
    name = f"{f.name.replace('.', '_')}__before"
    out = []
    contracts = [s for s in f.node.body if isinstance(s, ast.Expr) and s not in f.body and not isinstance(s.value, ast.Constant)]
    # Whether it ends is compared apart from this.
    contracts = [s for s in contracts if not ast.unparse(s).startswith("decreases(")]
    body: list[ast.stmt] = []
    # An error is only promised to callers that meet `requires`, so what is needed now must also hold wherever the error was promised.
    needs = [ast.Assert(x, None) for x in g.requires]
    needed = {ast.unparse(x) for x in g.requires}
    for error, when in f.raises:
        same = [w for e, w in g.raises if e == error]
        if not same:
            out.append(Finding("weaker", f"it no longer raises {error}"))
            continue
        still: ast.expr = same[0] if len(same) == 1 else ast.BoolOp(ast.Or(), same)
        others = [ast.UnaryOp(ast.Not(), w) for e, w in g.raises if e != error]
        still = ast.BoolOp(ast.And(), [still, *others]) if others else still
        body.append(ast.If(when, [*needs, ast.Assert(still, None), ast.Raise(ast.Name(error, ast.Load()), None)], []))
    if out:
        return out
    a = deepcopy(f.node.args)
    returns = f.node.returns
    leaving = f.name.endswith(".__exit__")
    if leaving:
        # What Python gives it cannot be used in it.
        a.vararg, a.posonlyargs, a.args = None, [], [*a.posonlyargs, *a.args][:1]
    if making := bool(f.sets):
        # Making an object is a function that returns it, and what was promised of `self` is then promised of the result.
        every = a.posonlyargs or a.args
        this, returns = every.pop(0).arg, ast.parse(str(next(iter(f.params.values()))), mode="eval").body
        contracts = [deepcopy(s) for s in contracts]
        for s in contracts:
            if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call) and isinstance(x := s.value.args[0], ast.Lambda):
                x.args.args = [ast.arg(this)]
            elif contract_call(s) == "modifies" and isinstance(s, ast.Expr) and isinstance(s.value, ast.Call):
                s.value.args = [x for x in s.value.args if ast.unparse(x) != this]
        contracts = [s for s in contracts if ast.unparse(s) != "modifies()"]
    given: list[ast.expr] = [ast.Name(p.arg, ast.Load()) for p in [*a.posonlyargs, *a.args]]
    what: ast.expr = ast.Name(f.node.name, ast.Load())
    if making:
        assert returns
        what = returns
    elif "." in f.name:
        # Outside the class, the object needs a type like any other parameter.
        owner = next(iter(f.params.values()))
        [*a.posonlyargs, *a.args][0].annotation = ast.parse(str(owner), mode="eval").body
        what = ast.Attribute(given.pop(0), f.node.name, ast.Load())
    if leaving:
        given = [ast.Constant(None)] * 3
    if "." in f.name:
        named = Named(ast.parse(str(next(iter(f.params.values()))), mode="eval").body)
        a, returns = named.visit(a), named.visit(deepcopy(returns)) if returns else None
    call: ast.expr = ast.Call(what, given, [ast.keyword(p.arg, ast.Name(p.arg, ast.Load())) for p in a.kwonlyargs])
    if f.waits:
        call = ast.Await(call)
    body.append(ast.Return(call) if making or f.ret.kind != "None" else ast.Expr(call))
    wrapper = (ast.AsyncFunctionDef if f.waits else ast.FunctionDef)(name=name, args=a, body=[*contracts, *body], decorator_list=[], returns=returns, type_params=[])
    # `def f[T]` and `class C[T]` have their type variables with them.
    around = [c for c in new.tree.body if isinstance(c, ast.ClassDef) and "." in f.name and c.name == f.name.split(".")[0]]
    wrapper.type_params = [p for x in [*around, f.node] for p in getattr(x, "type_params", [])]
    used = {n.func.id for s in contracts for n in ast.walk(s) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in NAMES}
    lines = [f"from pyproven import {n}" for n in sorted(used - new.contracts)]
    tree = ast.parse(source)
    tree.body += [*ast.parse("\n".join(lines)).body, wrapper]
    text = ast.unparse(ast.fix_missing_locations(tree))
    r = next(r for r in check(text, timeout, {name}, new.path, new.project.files) if r.name == name)
    if r.status == "unsupported":
        return [Finding("review", f"cannot compare: {r.message}")]
    for x in r.failures:
        if x.reason in ("trivial", "contradiction"):
            continue
        kind = "requires" if x.kind == "assert" and x.text in needed else x.kind
        told = f"{WORDS.get(kind, kind)}: {x.text.removesuffix(f', needed by {f.name}')}"
        out.append(Finding("weaker", told, x.example) if x.reason == "false" else Finding("review", f"could not decide this in time: {x.text}"))
    return out

