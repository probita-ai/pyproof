"""Contracts while a program runs, and the tests that are written from counterexamples."""

import subprocess
import sys
from pathlib import Path

import pytest

import pyproven
from pyproven import ensures, modifies, old, raises, requires, runtime
from pyproven.cli import main
from pyproven.runtime import ContractError, check_requires, holds


def half(n: int) -> int:
    requires(n % 2 == 0)
    ensures(lambda r: r * 2 == n)
    return n // 2


def test_requires_is_only_checked_when_asked() -> None:
    assert half(3) == 1
    check_requires()
    try:
        assert half(4) == 2
        with pytest.raises(ContractError, match="half was called with something that its requires"):
            half(3)
    finally:
        check_requires(False)
    assert half(3) == 1


def test_the_environment(tmp_path: Path) -> None:
    code = "from pyproven import requires\ndef f(n):\n    requires(n > 0)\nf(0)"
    for value, fails in (("1", True), ("0", False), ("", False)):
        r = subprocess.run([sys.executable, "-c", code], env={"PYPROVEN_CHECK_REQUIRES": value, "PYTHONPATH": str(Path(pyproven.__file__).parent.parent)}, capture_output=True, text=True)
        assert bool(r.returncode) == fails and ("ContractError" in r.stderr) == fails


def take(xs: list[int], n: int, wrong: int = 0) -> int:
    """Changes its parameter, to see that contracts mean the value passed in."""
    raises(ValueError, n > len(xs))
    requires(n >= 0)
    modifies(xs)
    ensures(lambda r: r == n and len(xs) == len(old(xs)) - n and all(xs[i] == old(xs[i]) for i in range(len(xs))) and old(len(xs)) >= r)
    given = n
    if n > len(xs) and wrong != 1:
        raise KeyError if wrong == 2 else ValueError
    while n > 0 and xs:
        xs.pop()
        n -= 1
    if wrong == 3:
        xs.append(1)
    return given


def quiet(xs: list[int]) -> int:
    ensures(lambda r: r == 0)
    xs.append(1)
    return 0


def test_holds() -> None:
    assert holds(take, [1, 2, 3], 2) == 2
    assert holds(take, [], n=1) is None
    with pytest.raises(ContractError, match="does not allow"):
        holds(take, [1], -1)
    with pytest.raises(ContractError, match="should raise ValueError"):
        holds(take, [], 1, 1)
    with pytest.raises(KeyError):
        holds(take, [], 1, 2)
    with pytest.raises(ContractError, match="promises"):
        holds(take, [1], 1, 3)
    with pytest.raises(ContractError, match="changes xs"):
        holds(quiet, [])
    assert not runtime.checking


SHOP = """from dataclasses import dataclass
import other
from pyproven import ensures, modifies, old, raises, requires
@dataclass(frozen=True)
class Item:
    price: int
def average(xs: list[int]) -> int:
    ensures(lambda r: True or r == 0)
    return 10 // len(xs)
def total(x: Item, n: int, /) -> int:
    requires(n > 0)
    ensures(lambda r: r > x.price)
    return x.price * n
def root(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    if n < -1:
        raise ValueError
    return n
def pick(d: dict[str, int], xs: list[int]) -> int:
    ensures(lambda r: r in xs)
    return d["a"]
def grow(xs: list[int]) -> None:
    modifies(xs)
    ensures(lambda: len(xs) == len(old(xs)) + 2)
    xs.append(1)
def calls(n: int) -> int:
    ensures(lambda r: r == n)
    return other.positive(n)
def cost(x: other.Thing) -> int:
    ensures(lambda r: r > 0)
    return x.size
def fine(n: int) -> int:
    ensures(lambda r: r == n)
    return n
def later(n: int) -> int:
    ensures(lambda r: r == 0)
    while n > 0:
        invariant_is_missing = n
        n -= 1
    return n
"""
OTHER = """from dataclasses import dataclass
from pyproven import ensures, requires
@dataclass(frozen=True)
class Thing:
    size: int
def positive(n: int) -> int:
    requires(n > 0)
    ensures(lambda r: r == n)
    return n
def total(n: int) -> int:
    ensures(lambda r: r > n)
    return n
"""


def test_tests_from_counterexamples(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (tmp_path / "pyproject.toml").write_text("")
    (tmp_path / "shop.py").write_text(SHOP)
    (tmp_path / "other.py").write_text(OTHER)
    file = tmp_path / "test_found.py"
    assert main(["check", str(tmp_path), "--tests", str(file)]) == 1
    assert "tests written to" in capsys.readouterr().out
    text = file.read_text()
    run = lambda: subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", str(file)], cwd=tmp_path, capture_output=True, text=True)  # noqa: E731
    out = run().stdout
    # Every one of them shows what is wrong.
    assert "passed" not in out and "error" not in out.splitlines()[-1], out
    for name in ("average", "total", "root", "pick", "grow", "calls", "cost"):
        assert f"def test_{name}" in text and f"FAILED test_found.py::test_{name}" in out, name
    assert "fine" not in text and "test_total_2" in text
    # And they pass once it is put right.
    (tmp_path / "other.py").write_text(OTHER.replace("    return n\n", "    return n + 1\n").replace("requires(n > 0)\n", "requires(n > 0)\n", 1).replace("r == n", "r == n + 1"))
    assert "test_total_2" not in run().stdout.split("short test summary")[-1] or "1 passed" in run().stdout


def test_other_files_are_left_alone(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (tmp_path / "a.py").write_text("from pyproven import ensures\ndef f(n: int) -> int:\n    ensures(lambda r: r > n)\n    return n\n")
    mine = tmp_path / "test_mine.py"
    mine.write_text("x = 1\n")
    assert main(["check", str(tmp_path / "a.py"), "--tests", str(mine)]) == 1
    assert mine.read_text() == "x = 1\n" and "left alone" in capsys.readouterr().out
