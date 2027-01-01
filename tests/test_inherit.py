"""Classes that are based on others."""

import pytest

from pyproven.ahead import fingerprint
from pyproven.diff import compare
from pyproven.project import load
from pyproven.verify import Report, check

HEAD = '''from dataclasses import dataclass, field
from typing import Generic, TypeVar
from pyproven import decreases, ensures, invariant, modifies, old, raises, requires

T = TypeVar("T")


class Account:
    def __init__(self, owner: str) -> None:
        ensures(lambda: self.owner == owner and self.balance == 0)
        self.owner = owner
        self.balance = 0

    def fee(self) -> int:
        ensures(lambda r: r == 1)
        return 1

    def pay(self, n: int) -> None:
        modifies(self)
        ensures(lambda: self.balance == old(self.balance) + n)
        self.balance += n

    def charge(self) -> None:
        modifies(self)
        ensures(lambda: self.balance <= old(self.balance))
        self.balance -= self.fee()


'''
SAVINGS = '''class Savings(Account):
    def __init__(self, owner: str, rate: int) -> None:
        ensures(lambda: self.owner == owner and self.balance == 0 and self.rate == rate)
        super().__init__(owner)
        self.rate = rate

    def fee(self) -> int:
        ensures(lambda r: r == FEE)
        return FEE

    def pay(self, n: int) -> None:
        modifies(self)
        ensures(lambda: self.balance == old(self.balance) + n + 1 and self.rate == old(self.rate))
        super().pay(n + 1)


'''


def reports(source: str) -> dict[str, Report]:
    return {r.name: r for r in check(HEAD + source)}


def status(source: str, name: str = "f") -> str:
    return reports(source)[name].status


def test_methods_are_proved_again() -> None:
    found = reports(SAVINGS.replace("FEE", "2"))
    assert {r.status for r in found.values()} == {"verified"}
    assert set(found) == {"Account.__init__", "Account.fee", "Account.pay", "Account.charge", "Savings.__init__", "Savings.fee", "Savings.pay", "Savings.charge", "Account.__init__ in Savings", "Account.pay in Savings"}
    # `charge` uses the `fee` of the class that it is called on.
    found = reports(SAVINGS.replace("FEE", "(-2)"))
    assert found["Account.charge"].status == "verified" and found["Savings.charge"].status == "not proved"


@pytest.mark.parametrize(
    "body, result",
    [
        ("s = Savings('a', 3)\n    s.pay(5)\n    return s.balance", 6),
        ("s = Savings('a', 3)\n    s.pay(5)\n    return s.rate", 3),
        ("s = Savings('a', 3)\n    s.charge()\n    return s.balance", None),
        ("a = Account('a')\n    a.pay(5)\n    return a.balance", 5),
        ("s = Savings('a', 3)\n    return s.fee()", 2),
        ("s = Savings('a', 3)\n    match s:\n        case Savings(rate=r, balance=b):\n            return r + b\n    return 9", 3),
    ],
)
def test_what_python_does(body: str, result: int | None) -> None:
    source = SAVINGS.replace("FEE", "2") + f"def f() -> int:\n    ensures(lambda r: r == WHAT)\n    {body}\n"
    names: dict[str, object] = {}
    exec(compile(HEAD + source, "<here>", "exec", dont_inherit=True), names)
    got = names["f"]()  # type: ignore[operator]
    assert result is None or got == result
    assert status(source.replace("WHAT", str(got))) == ("verified" if result is not None else "not proved")
    assert status(source.replace("WHAT", str(got + 1))) == "not proved"


@pytest.mark.parametrize(
    "line",
    [
        # Which class it is would matter for what its methods do.
        "a: Account = Savings('a', 1)",
        "total(Savings('a', 1))",
        "xs: list[Account] = [Savings('a', 1)]",
        "match Savings('a', 1):\n        case Account():\n            pass",
        "Account.pay(Savings('a', 1), 3)",
        "b = Savings('a', 1) == Savings('a', 1)",
    ],
)
def test_one_for_another(line: str) -> None:
    source = SAVINGS.replace("FEE", "2") + f"def total(a: Account) -> int:\n    ensures(lambda r: r == a.balance)\n    return a.balance\n\n\ndef f() -> int:\n    ensures(lambda r: r == 1)\n    {line}\n    return 1\n"
    assert status(source) == "unsupported"


THREE = '''class A:
    def __init__(self, n: int) -> None:
        ensures(lambda: self.a == n)
        self.a = n

    def go(self) -> int:
        ensures(lambda r: r == 1)
        return 1


class B(A):
    def __init__(self, n: int) -> None:
        ensures(lambda: self.a == n + 1 and self.b == n)
        super().__init__(n + 1)
        self.b = n

    def go(self) -> int:
        ensures(lambda r: r == 11)
        return super().go() + 10


class C(B):
    c: int

    def __init__(self, n: int) -> None:
        ensures(lambda: self.a == n + 1 and self.b == n and self.c == n + n)
        self.c = n + n
        super().__init__(n)

    def go(self) -> int:
        ensures(lambda r: r == 111)
        return super().go() + 100


'''


def test_three_in_a_line() -> None:
    found = reports(THREE)
    assert {r.status for r in found.values()} == {"verified"}, found
    assert {"A.go in C", "B.go in C", "A.__init__ in C", "B.__init__ in C"} <= set(found)
    assert reports(THREE.replace("r == 111", "r == 112"))["C.go"].status == "not proved"
    # Without one of its own, `super()` goes on to the next.
    less = THREE.replace('''    def go(self) -> int:
        ensures(lambda r: r == 11)
        return super().go() + 10
''', "").replace("r == 111", "r == 101")
    assert {r.status for r in reports(less).values()} == {"verified"}


def test_a_field_that_the_class_above_does_not_know() -> None:
    source = "class B(Account):\n    extra: int\n\n\ndef f() -> int:\n    ensures(lambda r: r == 0)\n    return B('a').balance\n"
    assert status(source, "B.__init__") == "unsupported"
    assert status(source) != "verified"
    assert status(source.replace("    extra: int", "    pass")) == "verified"


@pytest.mark.parametrize(
    "body",
    [
        "self.rate = self.balance\n        super().__init__(owner)",
        "self.pay(1)\n        super().__init__(owner)\n        self.rate = 1",
        "super().__init__(owner)\n        self.pay(1)\n        self.rate = 1",
        "super().__init__(owner)",
        "self.rate = 1",
        "super().pay(1)\n        super().__init__(owner)\n        self.rate = 1",
        "super(Savings, self).__init__(owner)\n        self.rate = 1",
        "Account.__init__(self, owner)\n        self.rate = 1",
        "super().__init__()\n        self.rate = 1",
        "super().nothing()\n        super().__init__(owner)\n        self.rate = 1",
        "self = Savings(owner)\n        super().__init__(owner)\n        self.rate = 1",
    ],
)
def test_init_in_the_wrong_order(body: str) -> None:
    source = f"class Savings(Account):\n    rate: int\n\n    def __init__(self, owner: str) -> None:\n        ensures(lambda: self.owner == owner)\n        {body}\n"
    assert status(source, "Savings.__init__") == "unsupported"
    assert status(source.replace(body, "super().__init__(owner)\n        self.rate = self.balance\n        self.pay(1)"), "Savings.__init__") == "verified"


def test_init_above_that_calls_what_is_not_ready() -> None:
    """Python runs the `setup` of B here, before B has given `extra` a value."""
    source = '''class A:
    def __init__(self) -> None:
        ensures(lambda: self.n == 1)
        self.n = 1
        self.setup()

    def setup(self) -> int:
        ensures(lambda r: r == self.n)
        return self.n


class B(A):
    def __init__(self) -> None:
        ensures(lambda: self.extra == 2)
        super().__init__()
        self.extra = 2

    def setup(self) -> int:
        ensures(lambda r: r == self.extra)
        return self.extra
'''
    found = reports(source)
    assert found["A.__init__"].status == "verified" and found["A.__init__ in B"].status == "unsupported" and found["B.__init__"].status == "conditional", found


def test_errors_from_above() -> None:
    source = '''class A:
    def __init__(self, n: int) -> None:
        raises(ValueError, n < 0)
        ensures(lambda: self.n == n)
        if n < 0:
            raise ValueError
        self.n = n


class B(A):
    def __init__(self, n: int) -> None:
        RAISES
        ensures(lambda: self.n == n)
        super().__init__(n)


class C(A):
    def __init__(self, n: int) -> None:
        ensures(lambda: self.n == n or n < 0)
        try:
            super().__init__(n)
        except ValueError:
            AFTER
'''
    source = source.replace("RAISES", "raises(ValueError, n < 0)").replace("AFTER", "self.n = 0")
    assert {r.status for r in reports(source).values()} == {"verified"}
    assert status(source.replace("raises(ValueError, n < 0)\n        ensures(lambda: self.n == n)\n        super", "ensures(lambda: self.n == n)\n        super"), "B.__init__") == "not proved"
    assert status(source.replace("self.n = 0", "pass"), "C.__init__") == "unsupported"


DATA = '''@dataclass
class Shape:
    name: str
    sides: int = 4

    def more(self) -> None:
        modifies(self)
        ensures(lambda: self.sides == old(self.sides) + 1)
        self.sides += 1


@dataclass
class Box(Shape):
    size: int = 2

    def more(self) -> None:
        modifies(self)
        ensures(lambda: self.sides == old(self.sides) + 2)
        super().more()
        super().more()


def f() -> Box:
    ensures(lambda r: r == WHAT)
    b = Box("b", size=3)
    b.more()
    return b
'''


def test_dataclasses() -> None:
    assert {r.status for r in reports(DATA.replace("WHAT", "Box('b', 6, 3)")).values()} == {"verified"}
    assert status(DATA.replace("WHAT", "Box('b', 5, 3)")) == "not proved"
    # The first class with that name is not the one that is used.
    assert status(DATA.replace("WHAT", "Box('b', 6, 3)").replace("@dataclass\nclass Box", "@dataclass(slots=True)\nclass Box"), "Box.more") == "unsupported"
    frozen = "@dataclass(frozen=True)\nclass A:\n    a: int\n\n    def twice(self) -> int:\n        ensures(lambda r: r == 2 * self.a)\n        return 2 * self.a\n\n\n@dataclass(frozen=True)\nclass B(A):\n    b: int\n\n\ndef f(n: int) -> int:\n    ensures(lambda r: r == 2 * n)\n    return B(n, 1).twice()\n"
    assert {r.status for r in reports(frozen).values()} == {"verified"}


@pytest.mark.parametrize(
    "above, below",
    [
        ("@dataclass\nclass A:", "class B(A):"),
        ("class A:", "@dataclass\nclass B(A):"),
        ("@dataclass(frozen=True)\nclass A:", "@dataclass\nclass B(A):"),
        ("@dataclass\nclass A(Generic[T]):", "@dataclass\nclass B(A[int]):"),
        ("@dataclass\nclass A(Generic[T]):", "@dataclass\nclass B(A):"),
        ("@dataclass\nclass A:", "@dataclass\nclass B(A, Generic[T]):"),
        ("@dataclass\nclass A:", "@dataclass\nclass B(A, Other):"),
        ("@dataclass\nclass A(Exception):", "@dataclass\nclass B(A):"),
        ("@dataclass\nclass A:", "@dataclass\nclass B(A):\n    n: int = 3"),
        ("@dataclass\nclass A:", "@dataclass\nclass B(A):\n    def n(self): pass"),
        ("@dataclass\nclass A:\n    def m(self): pass\n", "@dataclass\nclass B(A):\n    m: int"),
        ("@dataclass\nclass A:", "@dataclass\nclass B(A, metaclass=Other):"),
        ("@dataclass\nclass A:", "def change(x):\n    A.n = x\n\n\n@dataclass\nclass B(A):"),
    ],
)
def test_bases_that_are_not_supported(above: str, below: str) -> None:
    source = f"{above}\n    n: int\n\n\n{below}\n    k: int\n\n\ndef f(b: B) -> int:\n    ensures(lambda r: r == b.k)\n    return b.k\n"
    assert status(source) == "unsupported"


def test_a_method_without_a_contract_hides_the_one_above() -> None:
    source = "class B(Account):\n    def pay(self, n):\n        self.balance = 99\n\n\ndef f(b: B) -> None:\n    modifies(b)\n    ensures(lambda: b.balance == old(b.balance) + 1)\n    b.pay(1)\n"
    assert status(source) == "unsupported"
    assert status(source.replace("def pay", "def other")) == "verified"


def test_remembered_proofs_look_at_super() -> None:
    def prints(source: str) -> dict[str, str]:
        m = load(source)
        return {n: fingerprint(f) for n, f in m.functions.items()}

    a, b = prints(HEAD + THREE), prints(HEAD + THREE.replace("    def go(self) -> int:\n        ensures(lambda r: r == 11)\n        return super().go() + 10\n", "    pass\n"))
    assert a["C.go"] != b["C.go"] and a["A.go"] == b["A.go"]
    c = prints(HEAD + THREE.replace("self.a = n", "self.a = n\n        pass"))
    assert c["A.__init__"] != a["A.__init__"] and c["C.__init__"] == a["C.__init__"]


def test_diff() -> None:
    source = (HEAD + SAVINGS.replace("FEE", "2") + DATA.replace("WHAT", "Box('b', 6, 3)")).encode()
    assert {c.status for c in compare(source, source, 5000)} == {"ok"}
    weak = source.replace(b"self.balance == old(self.balance) + n + 1 and", b"self.balance > old(self.balance) + n and")
    assert {c.name: c.status for c in compare(source, weak, 5000)}["Savings.pay"] == "weaker"
    # What the class above promises no longer comes with it.
    alone = source.replace(b"class Savings(Account):", b"class Savings(Account):\n    def charge(self): pass\n")
    assert {c.name: c.status for c in compare(source, alone, 5000)}["Savings.charge"] == "weaker"


def test_self_type() -> None:
    source = "from typing import Self\n\n\nclass A:\n    def __init__(self) -> None:\n        ensures(lambda: self.n == 0)\n        self.n = 0\n\n    def up(self) -> Self:\n        modifies(self)\n        ensures(lambda r: r.n == old(self.n) + 1 and self.n == r.n)\n        self.n += 1\n        return self\n\n\nclass B(A):\n    pass\n\n\ndef f() -> int:\n    ensures(lambda r: r == 2)\n    b = B()\n    b.up().up()\n    return b.n\n"
    assert {r.status for r in reports(source).values()} == {"verified"}
    assert status(source.replace("r == 2", "r == 1")) == "not proved"
    found = reports(source.replace("-> Self", "-> 'A'"))
    assert found["A.up"].status == "verified" and found["B.up"].status == "unsupported" and "`Self`" in (found["B.up"].message or "")


def test_super_sees_async_methods() -> None:
    source = "class A:\n    def __init__(self) -> None:\n        ensures(lambda: self.x == 0)\n        self.x = 0\n\n    def f(self) -> int:\n        ensures(lambda r: r == 1)\n        return 1\n\n\nclass B(A):\n    async def f(self) -> int:\n        return 2\n\n\nclass D(B):\n    def g(self) -> int:\n        ensures(lambda r: r == 1)\n        return super().f()\n"
    assert status(source, "D.g") == "unsupported"
    assert status(source.replace("async def f", "async def other"), "D.g") == "verified"


def test_what_python_refuses_to_import() -> None:
    a, b = "class A:\n    def f(self) -> int:\n        ensures(lambda r: r == self.x)\n        return self.x\n\n    x: int\n\n\n", "class B(A):\n    pass\n\n\n"
    use = "def h(b: B) -> int:\n    ensures(lambda r: r == b.x)\n    return b.f()\n"
    assert status(a + b + use, "h") == "verified"
    assert status(b + a + use, "h") == "unsupported"
    late = "@dataclass\nclass A:\n    x: int = 0\n\n\n@dataclass\nclass B(A):\n    y: int\n\n\ndef h(b: B) -> int:\n    ensures(lambda r: r == b.x)\n    return b.x\n"
    assert status(late, "h") == "unsupported" and status(late.replace("y: int", "y: int = 1"), "h") == "verified"


def test_diff_with_self() -> None:
    source = "from typing import Self\nfrom dataclasses import dataclass\nfrom pyproven import ensures\n\n\n@dataclass(frozen=True)\nclass A:\n    n: int\n\n    def up(self, other: Self) -> Self:\n        ensures(lambda r: r.n == self.n + other.n)\n        return A(self.n + other.n)\n"
    assert {c.status for c in compare(source.encode(), source.encode(), 5000)} == {"ok"}
    quoted = source.replace("other: Self", "other: 'Self | None'").replace("r.n == self.n + other.n", "r.n >= self.n or other is not None").replace("self.n + other.n)", "self.n)")
    assert {c.status for c in compare(quoted.encode(), quoted.encode(), 5000)} == {"ok"}
    weak = source.replace("r.n == self.n + other.n", "r.n >= self.n + other.n")
    assert {c.status for c in compare(source.encode(), weak.encode(), 5000)} == {"weaker"}
