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
    # The class that a method is written in, which is not the one in its name if it is inherited.
    where: str = ""

    @property
    def sets(self) -> tuple[str, ...]:
        """The fields that have a value once this `__init__` is done. Called with `super()`, it only knows those of its own class."""
        if not self.name.split(" in ")[0].endswith(".__init__"):
            return ()
        return self.home.records[self.where].fields if " in " in self.name else self.params[next(iter(self.params))].fields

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


def is_super(x: ast.AST) -> bool:
    return isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == "super"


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
    # For other classes, see `Module.spoiled`.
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
        # What is not supported in a class that could not be read.
        self.unread: dict[str, str] = {}
        # Which class of this file another one is based on.
        self.bases: dict[str, str] = {}
        # Classes without a decorator in which something is replaced, as in `Account.pay = other`, and where that is.
        self.spoiled: dict[str, str] = {}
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
        # The functions and classes in this file. Many files change what is in a class without a decorator, and only that class
        # cannot be used then.
        self.defined = {s.name: "class" if isinstance(s, ast.ClassDef) and s.decorator_list else "plain" if isinstance(s, ast.ClassDef) else "function" for s in self.tree.body if isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}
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
        found = list(changes(self))
        self.changes = [c for c in found if not c.only]
        for c in found:
            if c.only and c.target:
                c.target.spoiled.setdefault(c.only, ast.unparse(c.at))
        for n in ast.walk(self.tree):
            x = n.value if isinstance(n, ast.Attribute) and not isinstance(n.ctx, ast.Load) and n.attr not in HARMLESS else n.args[0] if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("setattr", "delattr") and n.args else None
            if isinstance(x, ast.Name) and self.defined.get(x.id) == "plain":
                self.spoiled.setdefault(x.id, ast.unparse(n))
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
        todo: list[tuple[ast.stmt, str, Type | None, str]] = []
        for s in self.tree.body:
            if isinstance(s, ast.ClassDef) and (t := self.records.get(s.name)):
                todo += [(x, name, t, where) for x, name, where in self.methods(s)]
            else:
                todo.append((s, getattr(s, "name", ""), None, ""))
        for s, name, owner, where in todo:
            if isinstance(s, FUNCTIONS) and self.has_contract(s):
                report = self.reports[name] = Report(name, s.lineno)
                try:
                    if self.star:
                        raise Unsupported(s, "`from ... import *` could replace any name used here; import names one by one")
                    if self.patch:
                        raise Unsupported(self.patch, f"this can change what a function or builtin does: {ast.unparse(self.patch)}")
                    if other := self.project.changed(self, {self}):
                        raise Unsupported(s, other)
                    self.functions[name] = self.read(s, name, owner, where)
                except Unsupported as e:
                    refuse(report, e)
                if owner:
                    self.project.methods.setdefault(owner.key, {})[name.split(" in ")[0] if " in " in name else s.name] = self.functions.get(name) or str(report.message)
            elif self.has_contract(s):
                inside = [f for f in ast.walk(s) if isinstance(f, FUNCTIONS) and self.has_contract(f)]
                why = f" ({s.name}: {self.unread[s.name]})" if isinstance(s, ast.ClassDef) and s.name in self.unread else ""
                for f in inside or [s]:
                    self.misplaced.append(Report(getattr(f, "name", "<module>"), f.lineno))
                    refuse(self.misplaced[-1], Unsupported(f, "only plain functions at the top level of a file, and plain methods of classes that pyproven knows, can have contracts" + why if inside else "contracts belong inside a function"))

    def methods(self, c: ast.ClassDef) -> Iterator[tuple[ast.stmt, str, str]]:
        """The methods of a class with the names they are proved under, and the class that each is written in.

        Those that it inherits are proved again for it, since they can call others that it has itself. So are those that it
        replaces, as `Account.pay in Savings`, if `super()` can still reach them.
        """
        line = self.line(c.name)
        above = {n.attr for k in line for n in ast.walk(k) if isinstance(n, ast.Attribute) and is_super(n.value)}
        seen: set[str] = set()
        for k in line:
            own = [s for s in k.body if isinstance(s, FUNCTIONS)]
            for s in own:
                if s.name not in seen:
                    yield s, f"{c.name}.{s.name}", k.name
                elif s.name in above:
                    yield s, f"{k.name}.{s.name} in {c.name}", k.name
            seen |= {s.name for s in own}

    def has_contract(self, node: ast.AST) -> bool:
        # A file that uses pyproven at all may have taken one of the names from somewhere else, which is then refused.
        return bool(self.contracts) and any(contract_call(n) for n in ast.walk(node) if isinstance(n, ast.Call))

    def builtin(self, node: ast.AST, name: str) -> None:
        if self.bound[name]:
            raise Unsupported(node, f"`{name}` is given another meaning in this file")

    def record(self, c: ast.ClassDef) -> None:
        """A class with plain fields and methods. Any other one is left unknown, and refused where it is used."""
        if self.bound[c.name] != 1:
            return
        try:
            self.records[c.name], self.defaults[c.name] = self.fields(c)
            self.unread.pop(c.name, None)
        except Unsupported as e:
            self.unread[c.name] = str(e)

    def options(self, c: ast.ClassDef) -> dict[str, bool] | None:
        """What is given to `@dataclass`. None without it."""
        if not c.decorator_list:
            return None
        [d, *more] = c.decorator_list
        keywords = d.keywords if isinstance(d, ast.Call) and not d.args else []
        x = d.func if isinstance(d, ast.Call) and not d.args else d
        options = {k.arg: k.value.value for k in keywords if k.arg and isinstance(k.value, ast.Constant) and isinstance(k.value.value, bool)}
        if more or not (isinstance(x, ast.Name) and x.id == "dataclass" and self.comes_from("dataclass", "dataclasses")):
            raise Unsupported(c, "the only decorator that a class can have is `@dataclass`, imported from dataclasses by name")
        if len(options) != len(keywords) or not options.keys() <= {"frozen", "slots", "kw_only"} or options.get("kw_only"):
            raise Unsupported(c, f"these options are not supported: {ast.unparse(d)}")
        return options

    def line(self, name: str) -> list[ast.ClassDef]:
        """A class, and those that it is based on."""
        out = []
        while name:
            out.append(next(s for s in self.tree.body if isinstance(s, ast.ClassDef) and s.name == name))
            name = self.bases.get(name, "")
        return out

    def fields(self, c: ast.ClassDef) -> tuple[Type, dict[str, ast.expr]]:
        options = self.options(c)
        if c.keywords:
            raise Unsupported(c, f"this is not supported in a class: {ast.unparse(c.keywords[0])}")
        if why := self.spoiled.get(c.name):
            raise Unsupported(c, f"it is changed from outside: {why}")
        generic: list[ast.expr] = []
        fields: dict[str, Type] = {}
        defaults: dict[str, ast.expr] = {}
        frozen = bool(options and options.get("frozen"))
        taken: set[str] = set()
        match c.bases:
            case []:
                pass
            case [ast.Name(id="object")] if not self.bound["object"]:
                pass
            case [ast.Subscript(value=ast.Name(id="Generic"), slice=x)] if self.comes_from("Generic", "typing"):
                generic = x.elts if isinstance(x, ast.Tuple) else [x]
            case [ast.Name(id=name)] if name in self.defined:
                base = self.records.get(name)
                if not base:
                    raise Unsupported(c, f"its base class `{name}` cannot be used" + (f": {self.unread[name]}" if name in self.unread else ""))
                if self.line(name)[0].lineno > c.lineno:
                    raise Unsupported(c, f"its base class `{name}` is only defined further down")
                if base.given or getattr(c, "type_params", None):
                    raise Unsupported(c, "generic classes cannot be based on others, or the other way round")
                if base.alike == (options is None) or (base.kind == "record") != frozen:
                    raise Unsupported(c, f"it must be a {'frozen dataclass' if base.kind == 'record' else 'dataclass that is not frozen' if base.alike else 'class without a decorator'}, like its base class `{name}`")
                self.bases[c.name] = name
                fields, defaults = dict(zip(base.fields, base.args)), dict(self.defaults[name])
                taken = {s.name for k in self.line(name) for s in k.body if isinstance(s, FUNCTIONS)}
            case _:
                raise Unsupported(c, "it can only be based on one other class, which must be in the same file")
        names = self.variables(c, generic)
        if generic and len(names) != len(generic):
            raise Unsupported(c, 'Generic[...] takes type variables such as `T = TypeVar("T")`')
        methods = [s for s in c.body if isinstance(s, FUNCTIONS)]
        if twice := next((n for n, k in Counter(s.name for s in methods).items() if k > 1 or n in fields), None):
            raise Unsupported(c, f"it gives `{twice}` two meanings")
        taken |= {s.name for s in methods}

        def add(name: str, t: Type, at: ast.AST) -> None:
            if (changeable(t) and frozen) or t == NONE:
                raise Unsupported(at, f"its field `{name}` cannot be a {t}" + (" in a frozen class" if t != NONE else ""))
            if name.startswith("__") or name in taken or fields.get(name, t) != t:
                raise Unsupported(at, f"its field `{name}` needs a name that means nothing else")
            fields[name] = t

        for s in c.body:
            outside = [s.args, *s.decorator_list, *([s.returns] if s.returns else [])] if isinstance(s, FUNCTIONS) else [s]
            # `:=` in a default value or annotation gives the class another field value.
            if any(isinstance(n, ast.NamedExpr) for x in outside for n in ast.walk(x)):
                raise Unsupported(s, "`:=` is not supported in a class")
            if isinstance(s, FUNCTIONS):
                # A method does not change what the fields are. Only those with a contract can be called.
                if s.name.startswith("__") and s.name not in ("__enter__", "__exit__", "__repr__", "__str__") and (options is not None or s.name != "__init__"):
                    raise Unsupported(s, f"a class with `{s.name}` is not supported")
                if s.decorator_list and not all(isinstance(d, ast.Name) and d.id in ("property", "staticmethod", "classmethod") and not self.bound[d.id] for d in s.decorator_list):
                    raise Unsupported(s, f"this decorator is not supported in a class: @{ast.unparse(s.decorator_list[0])}")
                continue
            if isinstance(s, ast.Pass) or (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant)):
                continue
            if not (isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name)):
                raise Unsupported(s, f"only fields and methods are supported in a class: {ast.unparse(s).splitlines()[0]}")
            if s.value and options is None:
                raise Unsupported(s, f"give `{s.target.id}` its value in `__init__`, since here it belongs to the class")
            if options is not None and s.target.id in fields:
                raise Unsupported(s, f"it gives `{s.target.id}` two meanings")
            try:
                t = self.type(s.annotation, s, names)
                if s.value:
                    defaults[s.target.id] = self.start(s.value, t)
            except Unsupported as e:
                raise Unsupported(s, f"its field `{s.target.id}` cannot be used: {e}") from None
            add(s.target.id, t, s)
        if options is None and (init := next((s for s in methods if s.name == "__init__"), None)):
            for name, said, value, at in self.given_in(init):
                if said is None and name in fields:
                    continue
                try:
                    add(name, self.type(said, at, names) if said else self.kind_of(value, init, names), at)
                except Unsupported as e:
                    raise Unsupported(at, str(e) if str(e).startswith("its field") else f"its field `{name}` cannot be used: {e}") from None
        if not fields:
            raise Unsupported(c, "it has no fields")
        if options is not None and (late := next((b for a, b in zip(fields, list(fields)[1:]) if a in defaults and b not in defaults), None)):
            raise Unsupported(c, f"its field `{late}` needs a default value, since the one before it has one")
        kind = "record" if frozen else "object"
        return Type(kind, tuple(fields.values()), c.name, tuple(fields), str(self.path or ""), tuple(names.values()), options is not None), defaults

    def given_in(self, init: ast.FunctionDef | ast.AsyncFunctionDef) -> Iterator[tuple[str, ast.expr | None, ast.expr | None, ast.AST]]:
        """The fields that `__init__` gives a value: the name, the type if it is said, and the value."""
        this = next((p.arg for p in [*init.args.posonlyargs, *init.args.args]), None)

        def own(x: ast.expr) -> bool:
            return isinstance(x, ast.Attribute) and isinstance(x.value, ast.Name) and x.value.id == this

        found: list[tuple[str, ast.expr | None, ast.expr | None, ast.AST]] = []
        for s in [n for x in init.body for n in ast.walk(x)]:
            if isinstance(s, ast.AnnAssign) and own(s.target):
                found.append((s.target.attr, s.annotation, s.value, s))
            elif isinstance(s, ast.Assign):
                for t in s.targets:
                    pairs = zip(t.elts, s.value.elts) if isinstance(t, ast.Tuple) and isinstance(s.value, ast.Tuple) else [(x, None) for x in t.elts] if isinstance(t, ast.Tuple) else [(t, s.value)]
                    found += [(x.attr, None, v, s) for x, v in pairs if own(x)]
        # Where the type is said comes first, wherever it is.
        said = {n for n, t, _, _ in found if t}
        yield from [x for x in found if x[1] or x[0] not in said]

    def kind_of(self, x: ast.expr | None, init: ast.FunctionDef | ast.AsyncFunctionDef, names: dict[str, Type]) -> Type:
        """The type of a field that gets this value in `__init__`, where that is plain to see."""
        types = {p.arg: p.annotation for p in [*init.args.posonlyargs, *init.args.args, *init.args.kwonlyargs] if p.annotation}
        match x:
            case ast.Name(id=name) if name in types:
                return self.type(types[name], x, names)
            case ast.Call(func=ast.Name(id="list" | "dict" | "set" as kind), args=[ast.Name(id=name)], keywords=[]) if name in types and (t := self.type(types[name], x, names)).kind == kind:
                return t
            case ast.Call(func=ast.Attribute(value=ast.Name(id=name), attr="copy"), args=[], keywords=[]) if name in types and (t := self.type(types[name], x, names)).kind in ("list", "dict", "set"):
                return t
            case ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=int() | float() as v)) if not isinstance(v, bool):
                return {int: INT, float: FLOAT}[type(v)]
            case ast.Constant(value=bool() | int() | float() | str() as v):
                return {bool: BOOL, int: INT, float: FLOAT, str: STR}[type(v)]
        raise Unsupported(x or init, "say what type it has where it gets its value, as in `self.count: int = ...`")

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

    def read(self, f: ast.FunctionDef | ast.AsyncFunctionDef, name: str, owner: Type | None, where: str = "") -> Function:
        """`owner` is the class if this is a method, which is written in the class `where`."""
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
            word = n.id if isinstance(n, ast.Name) else n.attr if isinstance(n, ast.Attribute) else n.arg or "" if isinstance(n, ast.keyword) else ""
            if owner and word.startswith("__") and not word.endswith("__"):
                raise Unsupported(n, f"Python gives `{word}` another name inside a class; write it with one underscore")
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
        # What a method says about the class of its own object also fits the classes based on it.
        said = names | ({"Self": owner} if owner and self.comes_from("Self", "typing") else {})
        ignored = {p.arg for p in [*every[1:], *([a.vararg] if a.vararg else [])]} if leaving else set()
        if leaving:
            every = every[:1]
        this = [*a.posonlyargs, *a.args][:1] if owner else []
        if owner and not this:
            raise Unsupported(f, "a method needs a parameter for the object, such as self")
        params = {p.arg: owner if owner and p in this and p.annotation is None else self.parameter(p, said, p.annotation) for p in every}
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
        starting = bool(owner) and f.name == "__init__"
        if starting and (isinstance(f, ast.AsyncFunctionDef) or ast.unparse(f.returns or ast.Constant(None)) != "None"):
            raise Unsupported(f, "`__init__` returns nothing")
        ret = NONE if starting else self.parameter(f, said, f.returns)
        body = list(f.body)
        if isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str):
            body.pop(0)
        out = Function(self, f, params, ret, set(params) | ignored | {n for s in body for n in bound_names(s)}, body=body, names=names, name=name, where=where)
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
        if starting:
            # Python makes the object and then calls this to fill it in.
            this_one = this[0].arg
            out.modifies = list(dict.fromkeys([this_one, *out.modifies]))
            early = [*out.requires, *[x for _, x in out.raises], *([out.decreases] if out.decreases else []), *[n for n in ast.walk(f) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "old"]]
            for x in early:
                if any(isinstance(n, ast.Name) and n.id == this_one for n in ast.walk(x)):
                    raise Unsupported(x, f"`{this_one}` has no fields yet when `__init__` is called: {ast.unparse(x)}")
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

