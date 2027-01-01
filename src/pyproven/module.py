"""Reads a source file: which functions have contracts, what the contracts are, and what each name means.

Anything unclear is refused by raising Unsupported. Nothing is guessed.
"""

from __future__ import annotations

import ast
import builtins
import warnings
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING

from .outward import HARMLESS, Change, Thing, changes, moves_files
from .types import BOOL, CHANGING, FLOAT, INT, KEYS, NONE, STR, Known, Type, can_be_key, changeable, swap, wrong_key

if TYPE_CHECKING:
    from .project import Project

FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef)
CONTRACTS = {"requires", "ensures", "invariant", "decreases", "modifies", "raises"}
BUILTINS = {"len", "abs", "min", "max", "range", "enumerate", "all", "any", "int", "bool", "str", "float", "list", "dict", "set", "tuple"}
ERRORS = {"ArithmeticError", "AssertionError", "Exception", "IndexError", "KeyError", "LookupError", "NotImplementedError", "OverflowError", "RuntimeError", "TypeError", "ValueError", "ZeroDivisionError"}


class Unsupported(Exception):
    def __init__(self, node: ast.AST, message: str) -> None:
        super().__init__(message)
        self.line = getattr(node, "lineno", 0)


@dataclass
class Failure:
    line: int
    kind: str
    text: str
    reason: str
    example: dict[str, str] = field(default_factory=dict)
    result: str | None = None
    abstract: bool = False


@dataclass
class Report:
    name: str
    line: int
    status: str = "verified"
    goals: int = 0
    proved: int = 0
    terminates: bool = False
    failures: list[Failure] = field(default_factory=list)
    message: str | None = None
    message_line: int | None = None


# Told apart by which one it is, not by what is in it.
@dataclass(eq=False)
class Function:
    home: Module
    node: ast.FunctionDef | ast.AsyncFunctionDef
    params: dict[str, Type]
    ret: Type
    local: set[str]
    requires: list[ast.expr] = field(default_factory=list)
    ensures: list[ast.Lambda] = field(default_factory=list)
    raises: list[tuple[str, ast.expr]] = field(default_factory=list)
    modifies: list[str] = field(default_factory=list)
    decreases: ast.expr | None = None
    body: list[ast.stmt] = field(default_factory=list)
    # `Account.deposit` for a method.
    name: str = ""
    # The type variables, if it is generic.
    names: dict[str, Type] = field(default_factory=dict)

    @property
    def itself(self) -> bool:
        """Whether this is a method that always gives back its own object."""
        if "." not in self.name:
            return False
        this = next(iter(self.params))
        ends = [n.value for s in self.body for n in ast.walk(s) if isinstance(n, ast.Return)]
        return bool(ends) and self.ret == self.params[this] and all(isinstance(x, ast.Name) and x.id == this for x in ends) and this not in {n for s in self.body for n in bound_names(s)}

    @property
    def waits(self) -> bool:
        return isinstance(self.node, ast.AsyncFunctionDef)


def contract_call(node: ast.AST) -> str | None:
    if isinstance(node, ast.Expr):
        node = node.value
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in CONTRACTS:
        return node.func.id
    return None


def argument(node: ast.Expr) -> ast.expr:
    call = node.value
    assert isinstance(call, ast.Call)
    if len(call.args) != 1 or call.keywords or isinstance(call.args[0], ast.Starred):
        raise Unsupported(node, f"{ast.unparse(call.func)}(...) takes one value")
    return call.args[0]


def bound_names(node: ast.AST) -> Iterator[str]:
    """Every name that running this gives a value to, without going into functions and classes."""
    # What is worked out where a function or class is written, such as a default value, can still name things.
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
        for outer in [node.args, *([] if isinstance(node, ast.Lambda) else [*node.decorator_list, *([node.returns] if node.returns else [])])]:
            yield from bound_names(outer)
    if isinstance(node, ast.ClassDef):
        for outer in [*node.decorator_list, *node.bases, *node.keywords]:
            yield from bound_names(outer)
    if isinstance(node, ast.comprehension):
        # Its variable is only known inside, but `:=` reaches out of it.
        for outer in [node.iter, *node.ifs]:
            yield from bound_names(outer)
        return
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        yield node.name
        # `global x` in a function changes the module.
        for inner in ast.walk(node):
            if isinstance(inner, ast.Global):
                yield from inner.names
        return
    if isinstance(node, ast.Lambda):
        return
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        for alias in node.names:
            yield alias.asname or alias.name.split(".")[0]
    if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
        yield node.id
    if isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)) and node.name:
        yield node.name
    if isinstance(node, ast.MatchMapping) and node.rest:
        yield node.rest
    for child in ast.iter_child_nodes(node):
        yield from bound_names(child)


def dotted(node: ast.AST) -> str | None:
    """`shop.prices.total` as it is written, if that is all this is."""
    parts = []
    while isinstance(node, ast.Attribute):
        parts.append(node.attr)
        node = node.value
    return ".".join([node.id, *reversed(parts)]) if isinstance(node, ast.Name) else None


def patches(tree: ast.Module) -> ast.AST | None:
    """Code that plainly changes functions or builtins behind their names. Not every way of doing so can be seen."""
    # Classes without a decorator cannot be used by checked functions.
    functions = {s.name for s in tree.body if isinstance(s, FUNCTIONS) or (isinstance(s, ast.ClassDef) and s.decorator_list)}
    hidden = {"__code__", "__defaults__", "__kwdefaults__", "__globals__", "__builtins__"}
    for n in ast.walk(tree):
        if isinstance(n, ast.Name) and n.id in ("globals", "exec", "__builtins__"):
            return n
        if isinstance(n, ast.Attribute) and (n.attr in hidden or (not isinstance(n.ctx, ast.Load) and isinstance(n.value, ast.Name) and n.value.id in functions and n.attr not in HARMLESS)):
            return n
        # Giving something a new `__eq__` or the like can change a class under another name.
        if isinstance(n, ast.Attribute) and not isinstance(n.ctx, ast.Load) and n.attr.startswith("__") and n.attr.endswith("__") and n.attr not in HARMLESS:
            return n
        if isinstance(n, ast.Attribute) and n.attr == "modules" and isinstance(n.value, ast.Name) and n.value.id == "sys":
            return n
        if isinstance(n, ast.ImportFrom) and n.module == "sys" and any(a.name == "modules" for a in n.names):
            return n
        if isinstance(n, (ast.Import, ast.ImportFrom)) and ("builtins" in [a.name for a in n.names] or getattr(n, "module", None) == "builtins"):
            return n
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            if n.func.id in ("vars", "locals") and not n.args:
                return n
            if n.func.id in ("setattr", "delattr") and len(n.args) > 1 and isinstance(n.args[1], ast.Constant) and str(n.args[1].value).startswith("__"):
                return n
            if n.func.id in ("setattr", "delattr") and n.args and isinstance(n.args[0], ast.Name) and n.args[0].id in functions:
                return n
    return None


class Module:
    """One file. `Project` fills in what it imports, and then calls `prepare`, `read_classes` and `read_functions`."""

    def __init__(self, source: str | bytes, project: Project, path: Path | None = None, library: bool = False) -> None:
        self.project, self.path = project, path
        # Whether this is a part of pyproven, whose functions are proved by its tests.
        self.library = library
        self.tree = ast.parse(source)
        # Finds what Python only notices later, such as a `return` outside a function.
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            compile(source, "<file>", "exec", dont_inherit=True)
        self.bound: Counter[str] = Counter(n for s in self.tree.body for n in bound_names(s))
        # Without what the files of a package add to it.
        self.given = Counter(self.bound)
        # These three also have names such as `shop.prices.total`, for what is in a file that is imported as a whole.
        self.functions: dict[str, Function] = {}
        self.reports: dict[str, Report] = {}
        # Contracts in places where they cannot be checked.
        self.misplaced: list[Report] = []
        self.contracts: set[str] = set()
        self.records: dict[str, Type] = {}
        self.defaults: dict[str, dict[str, ast.expr]] = {}
        # What is not supported in a dataclass that could not be read.
        self.unread: dict[str, str] = {}
        # Each name imported at the top level: the file it comes from, or why that is not known, and its name there. That is
        # empty if it is the file itself.
        self.imports: dict[str, tuple[Module | str, str]] = {}
        # What `import shop.prices` gives each name: the parts, and whether the name is for the last of them, as with `as`.
        self.whole: dict[str, list[tuple[list[str], bool]]] = {}
        # Why an imported name cannot be used.
        self.unknown: dict[str, str] = {}
        # Names that may stand for a file of this project or something in one, for finding what changes those.
        self.things: dict[str, list[Thing]] = {}
        # What each name can be in the end, with those that the file gives itself.
        self.means: dict[str, set[Thing]] = {}
        # The files that looked at those.
        self.readers: set[Module] = set()
        # The functions and classes in this file. Classes without a decorator cannot be used by checked functions.
        self.defined = {s.name: "class" if isinstance(s, ast.ClassDef) and s.decorator_list else "other" if isinstance(s, ast.ClassDef) else "function" for s in self.tree.body if isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}
        self.moves = moves_files(self.tree) if path and path.name == "__init__.py" else False
        # Files of a package that take the place of what its `__init__.py` gives the same name, once they are imported.
        self.inside: set[str] = set()
        # The files that run when this one is imported.
        self.loads: set[Module] = set()
        # What this changes in files, its own included.
        self.changes: list[Change] = []
        self.star = False
        self.patch: ast.AST | None = None
        for s in ast.walk(self.tree):
            if isinstance(s, ast.ImportFrom):
                self.star |= any(a.name == "*" for a in s.names)
            # Contracts under another name would be missed, and a missed contract looks like a passed one.
            renamed = isinstance(s, ast.ImportFrom) and s.module == "pyproven" and (s not in self.tree.body or any(a.asname not in (None, a.name) or a.name == "*" for a in s.names))
            renamed |= isinstance(s, ast.ImportFrom) and (s.module or "").startswith("pyproven.") and any(a.name in CONTRACTS or a.name == "*" for a in s.names)
            if renamed or (isinstance(s, ast.Import) and any(a.name.split(".")[0] == "pyproven" and not (a.asname and a.name.startswith("pyproven.std.")) for a in s.names)):
                if isinstance(s, ast.Import) and all(a.name.startswith("pyproven.std.") for a in s.names):
                    raise ValueError(f"line {s.lineno}: import the library as in `from pyproven.std import ints`")
                raise ValueError(f"line {s.lineno}: import contracts by name at the top level of the file, as in `from pyproven import requires, ensures`")
        for s in self.tree.body:
            if isinstance(s, ast.ImportFrom) and s.module == "pyproven" and s.level == 0:
                self.contracts |= {a.name for a in s.names if a.name in CONTRACTS | {"old"} and a.asname in (None, a.name)}

    def dotted(self) -> list[str]:
        """What is written as a part of something imported, such as `prices.total`."""
        found = {d: None for n in ast.walk(self.tree) if isinstance(n, ast.Attribute) and (d := dotted(n))}
        return [d for d in found if (first := d.split(".")[0]) in self.imports or first in self.whole]

    def prepare(self) -> None:
        self.changes = list(changes(self))
        self.patch = patches(self.tree) or next((c.at for c in self.changes if c.target in (None, self)), None)
        for name in self.inside:
            self.bound[name] += 1

    def read_classes(self) -> bool:
        """Whether this found any that were not known before."""
        count = len(self.records)
        for s in self.tree.body:
            if isinstance(s, ast.ClassDef) and s.name not in self.records and not self.star and not self.patch:
                self.record(s)
        return len(self.records) > count

    def read_functions(self) -> None:
        todo: list[tuple[ast.stmt, str, Type | None]] = []
        for s in self.tree.body:
            if isinstance(s, ast.ClassDef) and (t := self.records.get(s.name)):
                todo += [(x, f"{s.name}.{x.name}", t) for x in s.body if isinstance(x, FUNCTIONS)]
            else:
                todo.append((s, getattr(s, "name", ""), None))
        for s, name, owner in todo:
            if isinstance(s, FUNCTIONS) and self.has_contract(s):
                report = self.reports[name] = Report(name, s.lineno)
                try:
                    if self.star:
                        raise Unsupported(s, "`from ... import *` could replace any name used here; import names one by one")
                    if self.patch:
                        raise Unsupported(self.patch, f"this can change what a function or builtin does: {ast.unparse(self.patch)}")
                    if other := self.project.changed(self, {self}):
                        raise Unsupported(s, other)
                    self.functions[name] = self.read(s, name, owner)
                except Unsupported as e:
                    refuse(report, e)
                if owner:
                    self.project.methods.setdefault(owner.key, {})[s.name] = self.functions.get(name) or str(report.message)
            elif self.has_contract(s):
                inside = [f for f in ast.walk(s) if isinstance(f, FUNCTIONS) and self.has_contract(f)]
                why = f" ({s.name}: {self.unread[s.name]})" if isinstance(s, ast.ClassDef) and s.name in self.unread else ""
                for f in inside or [s]:
                    self.misplaced.append(Report(getattr(f, "name", "<module>"), f.lineno))
                    refuse(self.misplaced[-1], Unsupported(f, "only plain functions at the top level of a file, and plain methods of dataclasses that pyproven knows, can have contracts" + why if inside else "contracts belong inside a function"))

    def has_contract(self, node: ast.AST) -> bool:
        # A file that uses pyproven at all may have taken one of the names from somewhere else, which is then refused.
        return bool(self.contracts) and any(contract_call(n) for n in ast.walk(node) if isinstance(n, ast.Call))

    def builtin(self, node: ast.AST, name: str) -> None:
        if self.bound[name]:
            raise Unsupported(node, f"`{name}` is given another meaning in this file")

    def record(self, c: ast.ClassDef) -> None:
        """A dataclass with plain fields and methods. Any other class is left unknown, and refused where it is used."""
        imported = any(isinstance(s, ast.ImportFrom) and s.module == "dataclasses" and s.level == 0 and any(a.name == "dataclass" and a.asname in (None, a.name) for a in s.names) for s in self.tree.body)
        if not imported or self.bound["dataclass"] != 1 or self.bound[c.name] != 1 or c.keywords or len(c.decorator_list) != 1:
            return
        generic = None
        match c.bases:
            case [ast.Subscript(value=ast.Name(id="Generic"), slice=x)] if self.comes_from("Generic", "typing"):
                generic = x.elts if isinstance(x, ast.Tuple) else [x]
            case [_, *_]:
                return
        d = c.decorator_list[0]
        # A class based on this one could stand in for it with other methods.
        if any(isinstance(n, ast.ClassDef) and any(isinstance(b, ast.Name) and b.id == c.name for b in n.bases) for n in ast.walk(self.tree)):
            return
        if isinstance(d, ast.Name) and d.id == "dataclass":
            d = ast.Call(d, [], [])
        if not (isinstance(d, ast.Call) and isinstance(d.func, ast.Name) and d.func.id == "dataclass" and not d.args and {k.arg for k in d.keywords} <= {"frozen", "slots", "kw_only"}):
            return
        options = {k.arg: k.value.value for k in d.keywords if isinstance(k.value, ast.Constant)}
        if len(options) != len(d.keywords) or not isinstance(options.get("frozen", False), bool) or options.get("kw_only"):
            return
        # `:=` in a default value or annotation gives the class another field value.
        if any(isinstance(n, ast.NamedExpr) for n in ast.walk(c)):
            return
        try:
            names = self.variables(c, [*(generic or [])])
            if generic and len(names) != len(generic):
                raise Unsupported(c, "Generic[...] takes type variables such as `T = TypeVar(\"T\")`")
        except Unsupported as e:
            self.unread[c.name] = str(e)
            return
        fields: dict[str, Type] = {}
        defaults: dict[str, ast.expr] = {}
        frozen = options.get("frozen", False)
        methods = {s.name for s in c.body if isinstance(s, FUNCTIONS)}
        if len(methods) < sum(isinstance(s, FUNCTIONS) for s in c.body):
            return
        for s in c.body:
            # A method does not change what the fields are. Only those with a contract can be called.
            if isinstance(s, FUNCTIONS) and not s.decorator_list and (not s.name.startswith("__") or s.name in ("__enter__", "__exit__")):
                continue
            if isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str):
                continue
            if not (isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name)) or s.target.id in fields or s.target.id in methods or s.target.id.startswith("__"):
                return
            try:
                t = self.type(s.annotation, s, names)
                if s.value:
                    defaults[s.target.id] = self.start(s.value, t)
            except Unsupported as e:
                self.unread[c.name] = f"its field `{s.target.id}` cannot be used: {e}"
                return
            if (changeable(t) and frozen) or t == NONE:
                self.unread[c.name] = f"its field `{s.target.id}` cannot be a {t}" + (" in a frozen class" if t != NONE else "")
                return
            self.unread.pop(c.name, None)
            fields[s.target.id] = t
        if fields:
            self.records[c.name] = Type("record" if frozen else "object", tuple(fields.values()), c.name, tuple(fields), str(self.path or ""), tuple(names.values()))
            self.defaults[c.name] = defaults

    def start(self, x: ast.expr, t: Type) -> ast.expr:
        """What a field gets if nothing is given for it."""
        match x:
            case ast.Call(func=ast.Name(id="field"), args=[], keywords=[ast.keyword(arg="default_factory", value=ast.Name(id="list" | "dict" | "set" as kind))]) if t.kind == kind and self.comes_from("field", "dataclasses"):
                self.builtin(x, kind)
                return ast.copy_location(ast.Call(ast.copy_location(ast.Name(kind, ast.Load()), x), [], []), x)
        self.default(x, t)
        return x

    def default(self, x: ast.expr, t: Type) -> None:
        number = x.operand if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.USub) else x
        if not isinstance(number, ast.Constant) or (x is not number and type(number.value) not in (int, float)) or type(number.value) not in (int, float, bool, str, type(None)):
            raise Unsupported(x, f"a default value must be a number, a string, True, False or None, or in a class field(default_factory=...) with list, dict or set: {ast.unparse(x)}")
        given = {int: INT, float: FLOAT, bool: BOOL, str: STR, type(None): NONE}[type(number.value)]
        if given != t and not (t.kind == "optional" and given in (NONE, t.args[0])):
            raise Unsupported(x, f"this default value is not a {t}: {ast.unparse(x)}")

    def type(self, node: ast.expr | None, at: ast.AST, names: dict[str, Type] | None = None) -> Type:
        """What an annotation means. `names` are the type variables of the function it is in."""
        if node is None:
            raise Unsupported(at, "a type is needed here, such as int or list[str]")
        match node:
            case ast.Constant(value=None):
                return NONE
            case ast.Constant(value=str() as said):
                # In quotes, as for a class that is not there yet when the function is written.
                try:
                    inside = ast.parse(said, mode="eval").body
                except SyntaxError:
                    raise Unsupported(at, f"this type cannot be read: {said}") from None
                return self.type(inside, at, names)
            case ast.Name(id=name) if names and name in names:
                return names[name]
            case ast.Name(id="int" | "bool" | "str" | "float" as name):
                self.builtin(at, name)
                return {"int": INT, "bool": BOOL, "str": STR, "float": FLOAT}[name]
            case ast.Name() | ast.Attribute() if (t := self.records.get(dotted(node) or "")):
                if t.given:
                    raise Unsupported(at, f"say what this is used for, as in {t.name}[{', '.join(['int'] * len(t.given))}]: {ast.unparse(node)}")
                return t
            case ast.Subscript(value=ast.Name() | ast.Attribute() as x) if (t := self.records.get(dotted(x) or "")):
                ts = [self.type(p, at, names) for p in (node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice])]
                if len(ts) != len(t.given):
                    raise Unsupported(at, f"{t.name} takes {len(t.given)} type{'' if len(t.given) == 1 else 's'} in [...]: {ast.unparse(node)}")
                return self.filled(t, dict(zip(t.given, ts)), at)
            case ast.BinOp(op=ast.BitOr()):
                sides = [self.type(x, at, names) for x in (node.left, node.right)]
                rest = [t for t in sides if t != NONE]
                if len(rest) == 1 and rest[0].kind != "optional":
                    return Type("optional", (rest[0],))
            case ast.Subscript(value=ast.Name(id="list" | "set" as name)):
                self.builtin(at, name)
                t = self.type(node.slice, at, names)
                if t != NONE and (name == "list" or can_be_key(t)):
                    return Type(name, (t,))
            case ast.Subscript(value=ast.Name(id="dict"), slice=ast.Tuple(elts=[key, value])):
                self.builtin(at, "dict")
                k, v = self.type(key, at, names), self.type(value, at, names)
                if can_be_key(k) and v != NONE:
                    return Type("dict", (k, v))
            case ast.Subscript(value=ast.Name(id="tuple"), slice=ast.Tuple(elts=parts)) if len(parts) >= 2:
                self.builtin(at, "tuple")
                ts = tuple(self.type(p, at, names) for p in parts)
                if NONE not in ts:
                    return Type("tuple", ts)
        why = self.unknown.get(dotted(node) or "") if isinstance(node, ast.Attribute) else self.unread.get(node.id) if isinstance(node, ast.Name) else None
        raise Unsupported(at, f"this type is not supported: {ast.unparse(node)}" + (f" ({why})" if why else ""))

    def filled(self, t: Type, known: Known, at: ast.AST) -> Type:
        """A generic class for what it is used for."""
        for v in t.given:
            if changeable(known[v]) or known[v] == NONE or known[v].kind in ("optional", "call"):
                raise Unsupported(at, f"{t.name} cannot be used for {known[v]}, only for types of values that cannot change and are not None")
        out = swap(t, known)
        if bad := wrong_key(out):
            raise Unsupported(at, f"{out} would have a {bad} in it, which is not supported")
        return out

    def comes_from(self, name: str, *files: str) -> bool:
        """Whether this name is the one imported from there, and nothing else."""
        return self.bound[name] == 1 and any(isinstance(s, ast.ImportFrom) and s.module in files and s.level == 0 and any(a.name == name and a.asname in (None, name) for a in s.names) for s in self.tree.body)

    def variables(self, f: ast.FunctionDef | ast.AsyncFunctionDef | ast.ClassDef, types: list[ast.expr], outer: dict[str, Type] | None = None) -> dict[str, Type]:
        """The type variables of a generic function or class: `def first[T](...)`, or `T = TypeVar("T")` where the types use it.

        `outer` are those of the class that a method is in.
        """
        found = []
        word = "class" if isinstance(f, ast.ClassDef) else "def"
        for p in getattr(f, "type_params", None) or []:
            if type(p).__name__ != "TypeVar" or p.bound or getattr(p, "default_value", None):
                raise Unsupported(f, f"only plain type variables are supported, as in `{word} {f.name}[T]`: {ast.unparse(p)}")
            if self.bound[p.name] or hasattr(builtins, p.name) or p.name in (outer or {}):
                raise Unsupported(f, f"the type variable `{p.name}` needs a name that means nothing else in this file")
            found.append(p.name)
        used = [n.id for x in types for n in ast.walk(x) if isinstance(n, ast.Name)]
        for s in self.tree.body:
            match s:
                case ast.Assign(targets=[ast.Name(id=name)], value=ast.Call(func=ast.Name(id="TypeVar"), args=[ast.Constant(value=said), *more], keywords=options)) if name in used and name not in found and name not in (outer or {}) and self.bound[name] == 1 and self.comes_from("TypeVar", "typing"):
                    if said != name or more or options:
                        raise Unsupported(f, f"only plain type variables are supported, as in `{name} = TypeVar(\"{name}\")`: {ast.unparse(s)}")
                    found.append(name)
        # In the order of `Generic[K, V]`.
        found.sort(key=lambda n: used.index(n) if n in used and isinstance(f, ast.ClassDef) else 0)
        return {n: Type("var", name=n, home=f"{self.path or ''}:{f.name}{'.' + next(iter(outer.values())).home if outer else ''}") for n in found}

    def parameter(self, p: ast.AST, names: dict[str, Type], said: ast.expr | None) -> Type:
        """The type of a parameter, a result or a variable, which can also be a function."""
        match said:
            case ast.Subscript(value=ast.Name(id="Callable"), slice=ast.Tuple(elts=[ast.List(elts=takes), gives])) if self.comes_from("Callable", "collections.abc", "typing"):
                ts = [self.type(x, p, names) for x in [*takes, gives]]
                if not takes or NONE in ts or any(map(changeable, ts)):
                    raise Unsupported(p, f"a function that is given or returned must take and give back values that cannot change: {ast.unparse(said)}")
                return Type("call", tuple(ts))
        return self.type(said, p, names)

    def read(self, f: ast.FunctionDef | ast.AsyncFunctionDef, name: str, owner: Type | None) -> Function:
        """`owner` is the class if this is a method."""
        if not owner and f.name in self.inside:
            raise Unsupported(f, f"`{f.name}` is also the name of a file or folder in this package, which takes its place when it is imported")
        if not owner and self.bound[f.name] != 1:
            raise Unsupported(f, f"`{f.name}` is defined more than once")
        if f.decorator_list:
            raise Unsupported(f.decorator_list[0], "decorators can change what a function does, so they are not supported")
        for n in ast.walk(f):
            # Even where it is never reached, `yield` makes calling the function do something else.
            if isinstance(n, (ast.Yield, ast.YieldFrom, ast.Global, ast.Nonlocal)):
                raise Unsupported(n, f"{type(n).__name__} is not supported")
        a = f.args
        leaving = bool(owner) and f.name == "__exit__"
        if leaving:
            # The error that Python gives it, if there is one, cannot be used.
            if isinstance(f, ast.AsyncFunctionDef) or a.kwarg or a.kwonlyargs or a.defaults or len([*a.posonlyargs, *a.args]) != (1 if a.vararg else 4):
                raise Unsupported(f, "write `def __exit__(self, kind, error, trace) -> None:` or `def __exit__(self, *args) -> None:`")
            if ast.unparse(f.returns or ast.Constant(0)) != "None":
                raise Unsupported(f, "`__exit__` can hide an error with what it returns, so it must return None here")
        elif a.vararg or a.kwarg:
            raise Unsupported(f, "*args and **kwargs are not supported")
        every = [*a.posonlyargs, *a.args, *a.kwonlyargs]
        outer = {v.name: v for v in owner.given} if owner else {}
        names = outer | self.variables(f, [x for x in [*(p.annotation for p in every), f.returns] if x], outer)
        ignored = {p.arg for p in [*every[1:], *([a.vararg] if a.vararg else [])]} if leaving else set()
        if leaving:
            every = every[:1]
        this = [*a.posonlyargs, *a.args][:1] if owner else []
        if owner and not this:
            raise Unsupported(f, "a method needs a parameter for the object, such as self")
        params = {p.arg: owner if owner and p in this and p.annotation is None else self.parameter(p, names, p.annotation) for p in every}
        if owner and params[this[0].arg] != owner:
            raise Unsupported(f, f"`{this[0].arg}` must be of the class itself")
        if isinstance(f, ast.AsyncFunctionDef) and (shared := [n for n, t in params.items() if changeable(t)]):
            raise Unsupported(f, f"an async function cannot take something that can change, since other tasks could change `{shared[0]}` while this one waits; take a tuple, or the values that are needed")
        if NONE in params.values():
            raise Unsupported(f, "a parameter cannot be None")
        plain = [*a.posonlyargs, *a.args]
        for p, default in [*zip(plain[len(plain) - len(a.defaults) :], a.defaults), *zip(a.kwonlyargs, a.kw_defaults)]:
            if default:
                self.default(default, params[p.arg])
        ret = self.parameter(f, names, f.returns)
        body = list(f.body)
        if isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str):
            body.pop(0)
        out = Function(self, f, params, ret, set(params) | ignored | {n for s in body for n in bound_names(s)}, body=body, names=names, name=name)
        if clash := out.local & set(names):
            raise Unsupported(f, f"`{min(clash)}` is both a type variable and a variable here")
        while body and (kind := contract_call(body[0])) in ("requires", "ensures", "decreases", "modifies", "raises"):
            s = body.pop(0)
            self.contract_name(s, kind, out)
            if kind == "raises":
                assert isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
                given = s.value.args
                if len(given) != 2 or s.value.keywords or not isinstance(given[0], ast.Name) or given[0].id not in ERRORS:
                    raise Unsupported(s, "write raises(ValueError, n < 0), with a built-in error and when it is raised")
                self.error(given[0], given[0].id, out)
                out.raises.append((given[0].id, given[1]))
                continue
            if kind == "modifies":
                assert isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
                for x in s.value.args:
                    if not isinstance(x, ast.Name) or params.get(x.id, INT).kind not in CHANGING:
                        raise Unsupported(s, "modifies(...) takes parameters that are lists, dicts, sets, or objects of a class whose fields can change")
                    out.modifies.append(x.id)
                if s.value.keywords or not s.value.args:
                    raise Unsupported(s, "modifies(...) takes one or more parameters")
                continue
            x = argument(s)
            if kind == "requires":
                out.requires.append(x)
            elif kind == "decreases":
                if out.decreases:
                    raise Unsupported(s, "one decreases(...) is enough")
                out.decreases = x
            else:
                if not isinstance(x, ast.Lambda):
                    raise Unsupported(s, "write the promise as a lambda, such as ensures(lambda r: r >= 0)")
                plain = len(x.args.args)
                if x.args.vararg or x.args.kwarg or x.args.kwonlyargs or x.args.posonlyargs or x.args.defaults or plain != (0 if ret == NONE else 1):
                    raise Unsupported(s, "the lambda takes the result and nothing else" if ret != NONE else "this function returns nothing, so write ensures(lambda: ...)")
                if ret.kind == "call" and isinstance(every := x.body, ast.Lambda):
                    e = every.args
                    if e.vararg or e.kwarg or e.kwonlyargs or e.posonlyargs or e.defaults or len(e.args) != len(ret.args) - 1:
                        raise Unsupported(s, f"the inner lambda takes what the returned function takes, as in ensures(lambda f: lambda {', '.join(f'x{i + 1}' for i in range(len(ret.args) - 1))}: ...)")
                out.ensures.append(x)
        placed = {id(s.value) for s in f.body if isinstance(s, ast.Expr) and s not in body}
        for loop in ast.walk(f):
            if isinstance(loop, (ast.For, ast.While)):
                for s in loop.body:
                    if contract_call(s) not in ("invariant", "decreases"):
                        break
                    assert isinstance(s, ast.Expr)
                    placed.add(id(s.value))
        for n in ast.walk(f):
            # Checked here because code that is never reached is not run, and its contracts would go unnoticed.
            if isinstance(n, ast.Call) and (kind := contract_call(n)) and id(n) not in placed:
                raise Unsupported(n, f"{kind}(...) must come first in a {'loop' if kind == 'invariant' else 'function or loop' if kind == 'decreases' else 'function'}")
        return out

    def error(self, at: ast.AST, name: str, f: Function) -> None:
        self.builtin(at, name)
        if name in f.local:
            raise Unsupported(at, f"`{name}` is given another meaning in this function")

    def contract_name(self, node: ast.AST, name: str, f: Function) -> None:
        if name not in self.contracts or self.bound[name] != 1 or name in f.local:
            raise Unsupported(node, f"`{name}` must be the one imported from pyproven")


def refuse(report: Report, e: Unsupported) -> None:
    report.status, report.message, report.message_line = "unsupported", str(e), e.line

