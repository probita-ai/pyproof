"""Classes whose fields can change, and methods with contracts."""

import pytest

from pyproven.runtime import ContractError, holds
from pyproven.verify import check

START = '''
from dataclasses import dataclass, field
from pyproven import requires, ensures, invariant, decreases, modifies, raises, old


@dataclass
class Account:
    owner: str
    balance: int = 0
    log: list[int] = field(default_factory=list)

    def put(self, n: int) -> None:
        requires(n > 0)
        modifies(self)
        ensures(lambda: self.balance == old(self.balance) + n)
        ensures(lambda: len(self.log) == len(old(self.log)) + 1 and self.log[-1] == n)
        self.balance += n
        self.log.append(n)

    def take(self, n: int) -> int:
        requires(n > 0)
        modifies(self)
        raises(ValueError, n > self.balance)
        ensures(lambda r: r == self.balance and r == old(self.balance) - n)
        if n > self.balance:
            raise ValueError("not enough")
        self.balance -= n
        return self.balance

    def rich(self, than: int = 100) -> bool:
        ensures(lambda r: r == (self.balance > than))
        return self.balance > than

    def total(self) -> int:
        modifies(self)
        ensures(lambda r: r >= old(self.balance) and self.balance == r)
        for x in self.log:
            invariant(self.balance >= old(self.balance))
            if x > 0:
                self.balance += x
        return self.balance


@dataclass(frozen=True)
class Point:
    x: int
    y: int

    def moved(self, dx: int) -> "Point":
        return Point(self.x + dx, self.y)

    def size(self) -> int:
        ensures(lambda r: r == abs(self.x) + abs(self.y))
        return abs(self.x) + abs(self.y)


@dataclass
class Bank:
    accounts: list[Account]
    names: dict[str, Account]
    main: Account


def move(a: Account, b: Account, n: int) -> None:
    requires(0 < n and n <= a.balance)
    modifies(a, b)
    ensures(lambda: a.balance == old(a.balance) - n and b.balance == old(b.balance) + n)
    ensures(lambda: a.balance + b.balance == old(a.balance) + old(b.balance))
    a.take(n)
    b.put(n)
'''


def verdict(body: str, name: str) -> tuple[str, str]:
    r = next(r for r in check(START + body, 5000) if r.name == name)
    return r.status, r.message or "; ".join(f"{f.kind} {f.text}" for f in r.failures)


def test_the_class_itself() -> None:
    got = {r.name: (r.status, r.message or r.failures) for r in check(START, 5000)}
    assert set(got) == {"Account.put", "Account.take", "Account.rich", "Account.total", "Point.size", "move"}
    assert {n for n, (s, _) in got.items() if s != "verified"} == set(), got


GOOD = {
    "made": "    ensures(lambda r: r.balance == 5 and r.owner == 'a' and len(r.log) == 1)\n    a = Account('a')\n    a.put(5)\n    return a\n|() -> Account",
    "same_owner": "    modifies(a)\n    ensures(lambda: a.owner == old(a.owner))\n    a.put(3)\n|(a: Account) -> None",
    "kept_log": "    requires(a.balance > 9)\n    modifies(a)\n    ensures(lambda: a.log == old(a.log))\n    a.take(3)\n|(a: Account) -> None",
    "alias": "    modifies(a)\n    ensures(lambda r: r == 7)\n    b = a\n    b.balance = 7\n    return a.balance\n|(a: Account) -> int",
    "apart": "    modifies(a)\n    ensures(lambda r: r == old(b.balance))\n    a.balance += 1\n    return b.balance\n|(a: Account, b: Account) -> int",
    "caught": "    ensures(lambda r: r == 0)\n    a = Account('x', 1)\n    try:\n        return a.take(2)\n    except ValueError:\n        return 0\n|() -> int",
    "in_list": "    requires(len(b.accounts) > 1)\n    modifies(b)\n    ensures(lambda: b.accounts[1].balance == old(b.accounts)[1].balance and b.accounts[0].balance == old(b.accounts)[0].balance + 2)\n    b.accounts[0].put(2)\n|(b: Bank) -> None",
    "a_field": "    modifies(b)\n    ensures(lambda: b.main.balance == 4 and b.accounts == old(b.accounts))\n    b.main.balance = 4\n|(b: Bank) -> None",
    "key": "    requires('x' in b.names)\n    modifies(b)\n    ensures(lambda: b.names['x'].owner == 'me')\n    b.names['x'].owner = 'me'\n|(b: Bank) -> None",
    "point": "    ensures(lambda r: r == 7)\n    return Point(-3, 4).size()\n|() -> int",
    "loop": "    modifies(a)\n    requires(all(x > 0 for x in xs))\n    ensures(lambda: a.owner == old(a.owner) and a.balance >= old(a.balance))\n    for x in xs:\n        invariant(a.balance >= old(a.balance))\n        a.put(x)\n|(a: Account, xs: list[int]) -> None",
    "maybe": "    ensures(lambda r: r >= 0 or a is not None)\n    return 0 if a is None else a.balance\n|(a: Account | None) -> int",
    "equal": "    ensures(lambda r: r)\n    return Account('a', 1) == Account('a', 1, [])\n|() -> bool",
    "quoted": "    ensures(lambda r: r.y == p.y)\n    return Point(1, p.y)\n|(p: 'Point') -> 'Point'",
    "swapped": "    modifies(a)\n    ensures(lambda: a.balance == len(old(a.log)))\n    a.balance, a.owner = len(a.log), 'x'\n|(a: Account) -> None",
}


@pytest.mark.parametrize("name", GOOD)
def test_good(name: str) -> None:
    body, head = GOOD[name].rsplit("\n|", 1)
    source = f"\n\ndef {name}{head.strip()}:\n{body}"
    assert verdict(source, name)[0] == "verified", verdict(source, name)


# What must not be proved, and what the answer has to mention.
BAD = {
    "unsaid": ("    ensures(lambda: True or a.balance == 1)\n    a.balance = 1\n|(a: Account) -> None", "modifies(a)"),
    "unsaid2": ("    ensures(lambda: a.balance >= 0 or a.balance < 0)\n    a.put(1)\n|(a: Account) -> None", "modifies(a)"),
    "log_moved": ("    modifies(a)\n    ensures(lambda: a.log == old(a.log))\n    a.put(3)\n|(a: Account) -> None", "ensures"),
    "balance_moved": ("    modifies(a)\n    ensures(lambda: a.balance == old(a.balance))\n    a.put(3)\n|(a: Account) -> None", "ensures"),
    "twice": ("    modifies(a)\n    ensures(lambda: a.balance == 1)\n    move(a, a, 1)\n|(a: Account) -> None", "same one"),
    "shared": ("    modifies(xs)\n    ensures(lambda r: len(r.log) == 0)\n    a = Account('a', 0, xs)\n    xs.append(1)\n    return a\n|(xs: list[int]) -> Account", "changed from outside"),
    "two_places": ("    modifies(b)\n    ensures(lambda: len(b.accounts) >= 0)\n    b.accounts.append(b.main)\n|(b: Bank) -> None", "changed from outside"),
    "held": ("    modifies(b)\n    ensures(lambda r: r == old(b.main.balance))\n    m = b.main\n    b.main.balance = 9\n    return m.balance\n|(b: Bank) -> int", "belongs to something else"),
    "typo": ("    modifies(a)\n    ensures(lambda: a.balance == 1)\n    a.balanse = 1\n|(a: Account) -> None", "cannot be changed"),
    "frozen": ("    ensures(lambda r: r == 1)\n    p.x = 1\n    return p.x\n|(p: Point) -> int", "cannot be changed"),
    "no_contract": ("    ensures(lambda r: r.y == p.y)\n    return p.moved(1)\n|(p: Point) -> Point", "no contract"),
    "going": ("    modifies(a)\n    ensures(lambda: a.balance >= 0 or a.balance < 0)\n    for x in a.log:\n        a.log.append(x)\n|(a: Account) -> None", "loop goes through"),
    "going_call": ("    modifies(a)\n    ensures(lambda: a.balance >= 0 or a.balance < 0)\n    for x in a.log:\n        a.put(1)\n|(a: Account) -> None", "loop goes through"),
    "going_part": ("    modifies(g)\n    requires(g == [[1, 2]])\n    ensures(lambda r: r == 2)\n    n = 0\n    for x in g[0:][0]:\n        invariant(n >= 0)\n        if len(g[0]) < 5:\n            g[0].append(3)\n        n += 1\n    return n\n|(g: list[list[int]]) -> int", "loop goes through"),
    "needs": ("    modifies(a)\n    ensures(lambda: a.owner == old(a.owner))\n    a.put(n)\n|(a: Account, n: int) -> None", "requires"),
    "raised": ("    modifies(a)\n    ensures(lambda: a.owner == old(a.owner))\n    a.take(1)\n|(a: Account) -> None", "raises"),
    "after_error": ("    modifies(a)\n    ensures(lambda: a.balance == old(a.balance))\n    try:\n        a.take(1)\n    except ValueError:\n        pass\n|(a: Account) -> None", "ensures"),
    "in_error": ("    modifies(b)\n    requires(len(b.accounts) > 0)\n    ensures(lambda: b.main == old(b.main))\n    try:\n        b.accounts[0].take(1)\n    except ValueError:\n        pass\n|(b: Bank) -> None", "needs to be a variable"),
    "result": ("    ensures(lambda r: r == a)\n    return a\n\n\ndef result(a: Account) -> int:\n    modifies(a)\n    ensures(lambda r: r == 1)\n    b = itself(a)\n    b.balance = 1\n    return a.balance\n|(a: Account) -> Account", "may be one of its arguments"),
    "deleted": ("    modifies(a)\n    ensures(lambda: a.balance == 0)\n    del a.balance\n|(a: Account) -> None", "not supported"),
}


@pytest.mark.parametrize("name", BAD)
def test_bad(name: str) -> None:
    text, why = BAD[name]
    body, head = text.rsplit("\n|", 1)
    source = f"\n\ndef {'itself' if name == 'result' else name}{head.strip()}:\n{body}"
    status, said = verdict(source, name)
    assert status != "verified" and why in said, (status, said)


@pytest.mark.parametrize("change", [
    ("@dataclass\nclass A", "@dataclass(eq=False)\nclass A"),
    ("@dataclass\nclass A", "@dataclass(order=True)\nclass A"),
    ("    n: int", "    n: int\n\n    def __post_init__(self) -> None:\n        self.n = 1"),
    ("    n: int", "    n: int\n\n    def __eq__(self, other: object) -> bool:\n        return True"),
    ("class A:", "class A(Base):"),
    ("def use", "def put(self: A) -> None:\n    self.n = 9\n\n\nA.add = put\n\n\ndef use"),
    ("    def add", "    def add(self) -> None:\n        pass\n\n    def add"),
    ("    def add", "    @staticmethod\n    def add"),
])
def test_classes_that_are_not_known(change: tuple[str, str]) -> None:
    source = '''
from dataclasses import dataclass
from pyproven import ensures, modifies, old


class Base:
    pass


@dataclass
class A:
    n: int

    def add(self) -> None:
        modifies(self)
        ensures(lambda: self.n == old(self.n) + 1)
        self.n += 1


def use(a: A) -> None:
    modifies(a)
    ensures(lambda: a.n == old(a.n) + 1)
    a.add()
'''
    assert {r.name: r.status for r in check(source)} == {"A.add": "verified", "use": "verified"}
    assert change[0] in source
    got = {r.name: r.status for r in check(source.replace(change[0], change[1], 1))}
    assert got["use"] == "unsupported" and "verified" not in got.values(), got


def test_holds() -> None:
    from tests_classes_here import Counter

    c = Counter(3)
    assert holds(c.add, 2) == 5 and c.n == 5
    with pytest.raises(ContractError, match="does not allow"):
        holds(c.add, -1)
    with pytest.raises(ContractError, match="changes self"):
        holds(Counter.quiet, self=c)


CART = '''
from dataclasses import dataclass, field
from pyproven import ensures, modifies, old, requires


@dataclass
class Cart:
    owner: str
    prices: list[int] = field(default_factory=list)

    def add(self, n: int) -> None:
        requires(n >= 0)
        modifies(self)
        ensures(lambda: len(self.prices) == len(old(self.prices)) + 1)
        self.prices.append(n)
'''


@pytest.mark.parametrize("old, new, expected", [
    ("self.prices.append(n)", "self.prices.append(n + 0)", []),
    ("requires(n >= 0)", "requires(n >= 1)", ["weaker"]),
    ("        self.prices.append(n)", "        self.prices.append(n)\n        self.owner = 'x'", ["weaker"]),
    ("+ 1)", "+ 1 or n == 3)", ["weaker"]),
    ("    owner: str", "    owner: int", ["review"]),
])
def test_diff(old: str, new: str, expected: list[str]) -> None:
    from pyproven.diff import compare

    assert old in CART
    [c] = compare(CART.encode(), CART.replace(old, new).encode(), 5000)
    assert c.name == "Cart.add" and [f.kind for f in c.findings] == expected, c.findings


def test_written_tests(tmp_path, monkeypatch) -> None:  # type: ignore[no-untyped-def]
    import subprocess
    import sys

    (tmp_path / "cart.py").write_text(CART.replace("self.prices.append(n)", "self.prices.append(n)\n        if n == 7:\n            self.prices.clear()"))
    run = lambda *a: subprocess.run([sys.executable, "-m", *a], cwd=tmp_path, capture_output=True, text=True)  # noqa: E731
    assert run("pyproven", "check", "cart.py", "--tests", "test_cart.py").returncode == 1
    written = (tmp_path / "test_cart.py").read_text()
    assert "from cart import Cart" in written and "holds(Cart.add, self=Cart(" in written, written
    out = run("pytest", "-q", "test_cart.py").stdout
    assert "ContractError" in out and "1 failed" in out, out


def test_a_remembered_proof_sees_a_changed_method(tmp_path) -> None:  # type: ignore[no-untyped-def]
    import subprocess
    import sys

    file = tmp_path / "a.py"
    use = "\n\ndef use(cs: list[Cart]) -> None:\n    requires(len(cs) > 0)\n    modifies(cs)\n    ensures(lambda: cs[0].owner == old(cs)[0].owner)\n    cs[0].add(1)\n"
    for body, ok in ((CART, True), (CART, True), (CART + "        self.owner = 'x'\n", False), (CART, True)):
        file.write_text(body + use)
        r = subprocess.run([sys.executable, "-m", "pyproven", "check", "a.py"], cwd=tmp_path, capture_output=True, text=True)
        assert (r.returncode == 0) == ok, r.stdout


def test_methods_from_other_files(tmp_path) -> None:  # type: ignore[no-untyped-def]
    import subprocess
    import sys

    (tmp_path / "shop").mkdir()
    (tmp_path / "pyproject.toml").write_text("")
    (tmp_path / "shop" / "__init__.py").write_text("")
    (tmp_path / "shop" / "cart.py").write_text(CART)
    app = "from pyproven import ensures, modifies, old\nfrom shop.cart import Cart\n\n\ndef two(c: Cart) -> None:\n    modifies(c)\n    ensures(lambda: len(c.prices) == len(old(c.prices)) + 2 and c.owner == old(c.owner))\n    c.add(1)\n    c.add(2)\n"
    (tmp_path / "app.py").write_text(app)
    for more in ([], ["--no-cache"], ["--jobs", "3", "--no-cache"], []):
        r = subprocess.run([sys.executable, "-m", "pyproven", "check", ".", *more], cwd=tmp_path, capture_output=True, text=True)
        assert r.returncode == 0 and "Cart.add" in r.stdout and "2 verified" in r.stdout, r.stdout
    (tmp_path / "shop" / "cart.py").write_text(CART.replace("self.prices.append(n)", "pass"))
    r = subprocess.run([sys.executable, "-m", "pyproven", "check", "."], cwd=tmp_path, capture_output=True, text=True)
    assert r.returncode == 1 and "conditional" in r.stdout, r.stdout


# Found in a review: each of these was proved, and is not what Python does.
PARTS = '''
from dataclasses import dataclass, field
from pyproven import ensures, modifies, old, requires


@dataclass
class A:
    v: int = 0
    log: list[int] = field(default_factory=list)

    def put(self, x: int) -> list[int]:
        modifies(self)
        ensures(lambda r: r == [x] and len(self.log) == len(old(self.log)) + 1 and self.log[-1] == x)
        ensures(lambda r: all(self.log[i] == old(self.log)[i] for i in range(len(self.log) - 1)))
        self.log.append(x)
        return [x]

    def bump(self, others: "list[A]") -> int:
        modifies(self)
        requires(len(others) == 1)
        ensures(lambda r: r == old(others)[0].v and self.v == old(self.v) + 1)
        self.v += 1
        return others[0].v

    def maybe(self, others: "list[A] | None") -> int:
        modifies(self)
        requires(others is not None and len(others) == 1)
        ensures(lambda r: r == old(others[0].v) and self.v == old(self.v) + 1)
        self.v += 1
        return others[0].v

    def among(self, others: "dict[int, A]") -> int:
        modifies(self)
        requires(1 in others)
        ensures(lambda r: r == old(others)[1].v and self.v == old(self.v) + 1)
        self.v += 1
        return others[1].v


def grow(h: list[list[int]]) -> None:
    requires(len(h) > 0)
    modifies(h)
    ensures(lambda: len(h) == len(old(h)))
    h[0].append(1)


def made() -> list[list[int]]:
    ensures(lambda r: r == [[0]])
    return [[0]]


def two() -> tuple[list[list[int]], list[list[int]]]:
    ensures(lambda r: r == ([[0]], [[0]]))
    g = [[0]]
    return g, list(g)
'''


@pytest.mark.parametrize("body", [
    "g = [[0]]\n    h = list(g)\n    h[0].append(1)\n    return len(g[0]) == 1",
    "g = [[0]]\n    h = g[:]\n    g[0].append(1)\n    return len(h[0]) == 1",
    "g = [[0]]\n    h = g + g\n    h[0].append(1)\n    return len(g[0]) == 1",
    "g = {1: [0]}\n    h = dict(g)\n    h[1].append(1)\n    return len(g[1]) == 1",
    "g = [A()]\n    h = g.copy()\n    h[0].v = 5\n    return g[0].v == 0",
    "g = [[0]]\n    grow(list(g))\n    return len(g[0]) == 1",
    "g = [[0]]\n    h = list(g)\n    grow(h)\n    return len(g[0]) == 1",
    "g = made()\n    h = list(g)\n    h[0].append(1)\n    return len(g[0]) == 1",
    "g = [[0]]\n    a, b = list(g), list(g)\n    a[0].append(1)\n    return len(b[0]) == 1",
    "g, h = two()\n    g[0].append(1)\n    return len(h[0]) == 1",
    "a = [A()]\n    return not (a[0].log == a[0].put(1))",
    "a = [A()]\n    return a[0].bump(a) == 0",
    "a = [A()]\n    return a[0].maybe(a) == 0",
    "a = {1: A()}\n    return a[1].among(a) == 0",
    "g = [A(), A()]\n    xs = [0, 0, 0]\n    g[xs.pop()].bump([A()])\n    return len(xs) == 1",
    "g = {0: A()}\n    xs = [0, 0, 0]\n    g[xs.pop()].put(1)\n    return len(xs) == 1",
    "g = [[0], [0]]\n    xs = [0, 0, 0]\n    g[xs.pop()] += [1]\n    return len(xs) == 1",
    "g = [A()]\n    k = A()\n    g[k.bump([A()])].bump([A()])\n    return k.v == 2",
    "g = [[0]]\n    try:\n        h = g[:]\n        return len(h[0]) == 1\n    finally:\n        g[0].append(1)\n    return len(g[0]) == 1",
])
def test_two_names_for_a_part(body: str) -> None:
    source = f"{PARTS}\n\ndef f() -> bool:\n    ensures(lambda r: r)\n    {body}\n"
    space: dict[str, object] = {"__name__": "x"}
    exec(source.replace("from __future__", ""), space)
    if space["f"]() is True:  # type: ignore[operator]
        assert "finally" in body
        return
    r = next(r for r in check(source, 5000) if r.name == "f")
    assert r.status != "verified", source


def test_copies_that_are_fine() -> None:
    for body in ("a = [A(), A(3)]\n    n = a[0].bump([A(7)])\n    return n == 7 and a[0].v == 1 and a[1].v == 3", "xs = [1]\n    ys = list(xs)\n    ys.append(2)\n    return len(xs) == 1", "g = [[0], [1]]\n    return len(g[1:]) == 1", "g = [[0], [1]]\n    h = [list(x) for x in g]\n    h[0].append(5)\n    return len(g[0]) == 1 and len(h[0]) == 2", "g = [[0], [0]]\n    xs = [0, 0]\n    g[xs.pop()].append(1)\n    return len(xs) == 1 and len(g[0]) == 2"):
        r = next(r for r in check(f"{PARTS}\n\ndef f() -> bool:\n    ensures(lambda r: r)\n    {body}\n", 5000) if r.name == "f")
        assert r.status == "verified", (body, r)


def test_messages_name_what_is_wrong(tmp_path) -> None:  # type: ignore[no-untyped-def]
    head = "from dataclasses import dataclass, field\nfrom pyproven import ensures, modifies\n\n\n"
    r = check(head + "@dataclass\nclass In:\n    n: int = 0\n\n\n@dataclass\nclass Out:\n    one: In = field(default_factory=In)\n\n    def get(self) -> int:\n        ensures(lambda r: r == self.one.n)\n        return self.one.n\n")[0]
    assert "`one`" in (r.message or "") and "default_factory=In" in (r.message or "")
    r = check(head + "def f(g: list[list[int]]) -> None:\n    modifies(g)\n    ensures(lambda: len(g) > 0)\n    h = list(g)\n    g.append([1])\n")[0]
    assert "[list(x) for x in " in (r.message or ""), r.message


# Found in a third review.
RELATIVES = PARTS + '''

def second(rows: list[list[int]], n: int) -> int:
    requires(len(rows) > 0)
    ensures(lambda r: r == len(rows[0]))
    return len(rows[0])


def reset(grid: list[list[list[int]]]) -> int:
    requires(len(grid) == 1)
    modifies(grid)
    ensures(lambda r: r == 0 and len(grid) == 1 and all(len(row) == 1 for row in grid) and all(all(len(c) == 0 for c in row) for row in grid))
    grid[0] = [[]]
    return 0


def breaks(a: A, k: int) -> None:
    modifies(a)
    raises(ValueError, k > 0)
    if k > 0:
        a.v = 5
        raise ValueError("no")


def passes_on(a: A, k: int) -> None:
    modifies(a)
    raises(ValueError, k > 0)
    v = a.v
    breaks(a, k)
    a.v = v


async def twins() -> list[list[int]]:
    ensures(lambda r: r == [[], []])
    row: list[int] = []
    return [row, row]


async def nested() -> list[list[list[int]]]:
    ensures(lambda r: r == [[[], []]])
    return await asyncio.gather(twins())
'''


@pytest.mark.parametrize("body", [
    "g = [[1]]\n    return g.copy() == [[g[0].pop()]]",
    "g = [[1]]\n    return list(g) == [[g[0].pop()]]",
    "g = [[1]]\n    return g[:] == [[g[0].pop()]]",
    "g = [[1]]\n    return not ((g + g) == [[g[0].pop() * 0 + 1][:0], []])",
    "g = [[0]]\n    return len((g + g)[g[0].pop()]) == 1",
    "g = [[1]]\n    return second(g.copy(), g[0].pop()) == 1",
    "g = [[1]]\n    return second(list(g), g[0].pop()) == 1",
    "d = [{'a': 1}]\n    return d.copy() == [{'a': d[0].pop('a')}]",
    "d = {1: [1]}\n    return dict(d) == {1: [d[1].pop()]}",
    "a = [A(1)]\n    return list(a) == [A(a[0].bump([A(1)]))]",
    "g: list[list[list[int]]] = [[[]]]\n    g[0][reset(g)].append(5)\n    return all(all(len(c) == 1 for c in row) for row in g)",
    "g: list[list[list[int]]] = [[[]]]\n    g[0][reset(g)] = [5]\n    return all(all(len(c) == 1 for c in row) for row in g)",
    "a = A(0)\n    try:\n        passes_on(a, 1)\n    except ValueError:\n        pass\n    return a.v == 0",
])
def test_things_held_while_they_change(body: str) -> None:
    source = f"import asyncio\n{RELATIVES}\n\ndef f() -> bool:\n    ensures(lambda r: r)\n    {body}\n".replace("modifies, old, requires", "modifies, old, raises, requires")
    space: dict[str, object] = {"__name__": "x"}
    exec(source, space)
    assert space["f"]() is False, body  # type: ignore[operator]
    r = next(r for r in check(source, 5000) if r.name == "f")
    assert r.status != "verified", source


def test_gathered_lists_that_are_shared() -> None:
    source = f"import asyncio\n{RELATIVES}\n\nasync def f() -> int:\n    ensures(lambda r: r == 0)\n    x = await nested()\n    x[0][0].append(1)\n    return len(x[0][1])\n".replace("modifies, old, requires", "modifies, old, raises, requires")
    got = {r.name: r.status for r in check(source, 5000)}
    assert got["nested"] == got["passes_on"] == got["reset"] == "verified" and got["f"] == "unsupported"


@pytest.mark.parametrize("body", [
    "s = S({})\n    s.d[refresh(s)] = 5\n    return 0 in s.d",
    "s = S({}, [1])\n    s.xs[s.again()] = 5\n    return s.xs[0] == 5",
    "s = S({}, [])\n    s.xs.append(s.again())\n    return len(s.xs) == 1",
    "s = S({}, [], [[1]])\n    s.rows[0].append(s.row_again())\n    return len(s.rows[0]) == 2",
    "t = T(S({}))\n    t.s.xs.append(t.through())\n    return len(t.s.xs) == 1",
])
def test_an_equal_list_is_not_the_same_one(body: str) -> None:
    source = f'''
from dataclasses import dataclass, field
from pyproven import ensures, modifies, requires


@dataclass
class S:
    d: dict[int, int]
    xs: list[int] = field(default_factory=list)
    rows: list[list[int]] = field(default_factory=list)

    def again(self) -> int:
        modifies(self)
        ensures(lambda r: r == 0)
        self.xs = list(self.xs)
        return 0

    def row_again(self) -> int:
        modifies(self)
        requires(len(self.rows) > 0)
        ensures(lambda r: r == 0)
        self.rows[0] = list(self.rows[0])
        return 0


@dataclass
class T:
    s: S

    def through(self) -> int:
        modifies(self)
        ensures(lambda r: r == 0)
        return self.s.again()


def refresh(s: S) -> int:
    modifies(s)
    ensures(lambda r: r == 0)
    s.d = dict(s.d)
    return 0


def f() -> bool:
    ensures(lambda r: r)
    {body}
'''
    space: dict[str, object] = {"__name__": "x"}
    exec(source, space)
    assert space["f"]() is False, body  # type: ignore[operator]
    got = {r.name: r.status for r in check(source, 5000)}
    assert got.pop("f") != "verified" and set(got.values()) == {"verified"}, got


BOXES = '''
from dataclasses import dataclass, field
from pyproven import ensures, modifies, requires


@dataclass
class Box:
    items: list[int]
    names: dict[str, int] = field(default_factory=dict)


@dataclass
class S:
    box: Box

    def swap(self) -> int:
        ensures(lambda r: r == 0)
        self.box.items = list(self.box.items)
        return 0


def quiet(s: S) -> int:
    ensures(lambda r: r == 0)
    s.box.items = list(s.box.items)
    return 0


def each(ss: list[S]) -> int:
    ensures(lambda r: r == 0)
    for s in ss:
        s.box.items = list(s.box.items)
    return 0


def whole(s: S) -> int:
    ensures(lambda r: r == 0)
    s.box = Box(list(s.box.items), dict(s.box.names))
    return 0


def said(s: S) -> int:
    modifies(s)
    ensures(lambda r: r == 0 and s.box.items == old(s.box.items))
    s.box.items = list(s.box.items)
    return 0


def push(s: S) -> None:
    modifies(s)
    requires(len(s.box.items) == 0)
    ensures(lambda: len(s.box.items) == 1)
    s.box.items.append(said(s))


def push_after(s: S) -> None:
    modifies(s)
    requires(len(s.box.items) == 0)
    ensures(lambda: len(s.box.items) == 1)
    n = said(s)
    s.box.items.append(n)


def same_number(s: S) -> None:
    modifies(s)
    ensures(lambda: "a" not in s.box.names)
    if "a" in s.box.names:
        del s.box.names["a"]


def forget(b: Box, k: str) -> None:
    requires(k in b.names)
    modifies(b)
    ensures(lambda: k not in b.names and b.items == old(b.items))
    del b.names[k]


def forget_missing(b: Box, k: str) -> None:
    modifies(b)
    del b.names[k]


def forget_quietly(b: Box, k: str) -> None:
    requires(k in b.names)
    del b.names[k]
'''.replace("modifies, requires", "modifies, old, requires")


def test_an_equal_copy_deep_inside_needs_modifies() -> None:
    got = {r.name: r for r in check(BOXES)}
    for name in ("S.swap", "quiet", "each", "whole", "forget_quietly"):
        assert got[name].status == "unsupported", name
    assert "add modifies(s)" in str(got["quiet"])
    assert got["push"].status != "verified"
    for name in ("said", "push_after", "same_number", "forget"):
        assert got[name].status == "verified", (name, got[name])
    assert got["forget_missing"].status == "not proved"


def test_names_that_python_changes() -> None:
    """Inside a class, `__help` means `_A__help`, which is not there."""
    source = "from dataclasses import dataclass\nfrom pyproven import ensures\n\n\ndef __help(n: int) -> int:\n    ensures(lambda r: r == n)\n    return n\n\n\n@dataclass\nclass A:\n    n: int\n\n    def get(self) -> int:\n        ensures(lambda r: r == self.n)\n        return __help(self.n)\n"
    assert {r.name: r.status for r in check(source)} == {"__help": "verified", "A.get": "unsupported"}
    assert {r.status for r in check(source.replace("__help", "_help"))} == {"verified"}
