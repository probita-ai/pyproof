"""Finds contracts that are too weak to notice a changed body.

A proof says that the body meets the contract, not that the contract is worth meeting. So this makes small changes to
each body and proves it again. If that still works, and the result can differ, the contract leaves something out.
"""

from __future__ import annotations

import ast
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field

import z3

from .module import Function, Module, Report, contract_call
from .project import load
from .types import PLAIN, Type, changeable, show
from .values import Ref
from .verify import Run, prove

FLIPS: dict[type[ast.AST], type[ast.AST]] = {
    ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE, ast.GtE: ast.Gt, ast.Eq: ast.NotEq, ast.NotEq: ast.Eq,
    ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Add, ast.FloorDiv: ast.Mult, ast.Mod: ast.FloorDiv, ast.Div: ast.Mult,
    ast.And: ast.Or, ast.Or: ast.And, ast.In: ast.NotIn, ast.NotIn: ast.In, ast.Is: ast.IsNot, ast.IsNot: ast.Is,
}  # fmt: skip


@dataclass
class Survivor:
    line: int
    source: str
    change: str
    # An input for which the changed body does something else, if one was found.
    example: dict[str, str] = field(default_factory=dict)


@dataclass
class Audit:
    name: str
    line: int
    tried: int = 0
    caught: int = 0
    # Changes that make no difference to the result.
    harmless: int = 0
    survivors: list[Survivor] = field(default_factory=list)


Swap = tuple[int, str, str, Callable[[], None], Callable[[], None]]


def replacing(owner: object, name: str, new: object) -> tuple[Callable[[], None], Callable[[], None]]:
    old = getattr(owner, name)
    return (lambda: setattr(owner, name, new)), (lambda: setattr(owner, name, old))


def changes(body: list[ast.stmt]) -> Iterator[Swap]:
    todo: list[ast.AST] = list(body)
    while todo:
        n = todo.pop(0)
        # Contracts and assertions are what the body is measured against.
        if contract_call(n) or isinstance(n, (ast.Assert, ast.Raise)):
            continue
        todo += list(ast.iter_child_nodes(n))
        line = getattr(n, "lineno", 0)
        if isinstance(n, ast.Compare):
            for i, op in enumerate(n.ops):
                if new := FLIPS.get(type(op)):
                    ops = [*n.ops]
                    ops[i] = new()  # type: ignore[call-overload]
                    yield line, ast.unparse(n), f"{type(op).__name__} to {new.__name__}", *replacing(n, "ops", ops)
        elif isinstance(n, (ast.BinOp, ast.BoolOp, ast.AugAssign)) and (new := FLIPS.get(type(n.op))):
            yield line, ast.unparse(n), f"{type(n.op).__name__} to {new.__name__}", *replacing(n, "op", new())
        elif isinstance(n, ast.Name) and n.id in ("min", "max"):
            other = "max" if n.id == "min" else "min"
            yield line, n.id, f"{n.id} to {other}", *replacing(n, "id", other)
        elif isinstance(n, ast.Constant) and type(n.value) is int:
            yield line, ast.unparse(n), f"{n.value} to {n.value + 1}", *replacing(n, "value", n.value + 1)
        elif isinstance(n, ast.Constant) and type(n.value) is bool:
            yield line, ast.unparse(n), f"{n.value} to {not n.value}", *replacing(n, "value", not n.value)
        elif isinstance(n, (ast.If, ast.IfExp)):
            yield line, ast.unparse(n.test), "always true", *replacing(n, "test", ast.copy_location(ast.Constant(True), n.test))
        for name in ("body", "orelse"):
            inside = getattr(n, name, None)
            if isinstance(inside, list):
                for i, s in enumerate(inside):
                    if isinstance(s, (ast.Expr, ast.AugAssign, ast.Assign)) and not contract_call(s):
                        yield s.lineno, ast.unparse(s), "left out", *replacing(n, name, [*inside[:i], ast.copy_location(ast.Pass(), s), *inside[i + 1 :]])


def body_changes(f: Function) -> Iterator[Swap]:
    yield from changes(f.body)
    for i, s in enumerate(f.body):
        if isinstance(s, (ast.Expr, ast.AugAssign, ast.Assign)) and not contract_call(s):
            yield s.lineno, ast.unparse(s), "left out", *replacing(f, "body", [*f.body[:i], ast.copy_location(ast.Pass(), s), *f.body[i + 1 :]])


def run(f: Function) -> Run:
    return Run(f, Report(f.name, 0), 1000, dry=True).go()


def holds_dict(t: Type) -> bool:
    return t.kind == "dict" or any(map(holds_dict, t.args))


def differs(a: Run, b: Run, timeout: int) -> tuple[str, dict[str, str]]:
    """Whether two versions of a function can give different results: "yes" with an input, "no" or "unknown".

    What an error says is not compared.
    """
    if any(x.abstract for r in (a, b) for x in r.exits) or a.report.status != "verified" or b.report.status != "verified":
        return "unknown", {}
    results = [a.f.ret, *[a.f.params[n] for n in a.f.modifies]]
    # The order of a dict is not known here, and neither is it seen from the values whether a list is a new one.
    sure = (not changeable(a.f.ret) or (a.new and b.new)) and not any(holds_dict(t) for t in results)
    for x in a.exits:
        for y in b.exits:
            same = [z3.BoolVal(x.error == y.error)]
            if x.error == y.error:
                same += [v == w for v, w in zip(x.values, y.values)]
            s = z3.Solver()
            s.set("timeout", min(timeout, 2000))
            s.add(*x.facts, *y.facts, z3.Not(z3.And(*same)))
            answer = s.check()
            # What is past the end of a list can differ without meaning anything.
            if answer == z3.sat and all(t in PLAIN for t in results if t.kind != "None"):
                m = s.model()
                example = {p: show(m, v.t, a.entry_heap[v.id] if isinstance(v, Ref) else v.e) for p, v in a.entry.items()}
                # A dict or set that cannot be written out may not exist.
                if not any("?" == x for x in example.values()):
                    return "yes", example or {"any input": "all"}
            sure &= answer == z3.unsat
    return ("no" if sure else "unknown"), {}


def audit(source: str | bytes, timeout: int = 10_000) -> list[Audit]:
    """The functions of a file whose contracts are all proved."""
    try:
        return audited(load(source), timeout)
    except RecursionError:
        raise ValueError("this file is too deeply nested") from None


def audited(m: Module, timeout: int) -> list[Audit]:
    if bad := [r.name for r in prove(m, timeout) if r.status != "verified"]:
        raise ValueError(f"audit needs a file where everything is proved; {', '.join(bad)} is not")
    out = []
    for name, f in m.functions.items():
        # Methods that a class inherits are looked at where they are written.
        again = f.where and name != f"{f.where}.{f.node.name}"
        if f.home is not m or again or not (f.ensures or f.raises):
            continue
        r = Audit(name, f.node.lineno)
        out.append(r)
        first = run(f)
        for line, text, change, do, undo in body_changes(f):
            do()
            m.project.makes_new.clear()
            m.project.compares.clear()
            m.project.touched.clear()
            try:
                report = Report(name, 0)
                Run(f, report, min(timeout, 2000)).go()
                r.tried += 1
                if report.status != "verified":
                    r.caught += 1
                    continue
                answer, example = differs(first, run(f), timeout)
            finally:
                undo()
                m.project.makes_new.clear()
                m.project.compares.clear()
                m.project.touched.clear()
            if answer == "no":
                r.harmless += 1
            else:
                r.survivors.append(Survivor(line, " ".join(text.split()), change, example))
    return out
