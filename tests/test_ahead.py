"""Proofs in several processes, and proofs that are remembered."""

from dataclasses import asdict
from pathlib import Path

import pytest
from test_files import HEAD, ITEM, write

from pyproven import ahead
from pyproven.ahead import Memory, prove_ahead
from pyproven.cli import main, read
from pyproven.module import Module
from pyproven.verify import prove

LIB = HEAD + ITEM + """def low(n: int) -> int:
    ensures(lambda r: r == n)
    return n
def wrong(n: int) -> int:
    ensures(lambda r: r > n)
    return n
def same(xs: list[int]) -> list[int]:
    ensures(lambda r: r == xs)
    return list(xs)
"""
APP = "import lib\nfrom lib import low\n" + HEAD + """def use(n: int) -> int:
    ensures(lambda r: r == n + 1)
    return low(n) + 1
def weak(n: int) -> int:
    ensures(lambda r: r > n)
    return lib.wrong(n)
def item(n: int) -> int:
    ensures(lambda r: r == 1)
    return lib.Item(n).count
def back(n: int) -> int:
    requires(n >= 0)
    decreases(n)
    ensures(lambda r: r == 0)
    return 0 if n == 0 else back(n - 1)
def refused(n: int) -> int:
    ensures(lambda r: r == 0)
    return hash(n) - hash(n)
def grown(xs: list[int]) -> int:
    ensures(lambda r: r == len(xs) + 1)
    ys = lib.same(xs)
    ys.append(1)
    return len(ys)
"""


def project(top: Path) -> list[Module]:
    found, errors = read([top / "app.py", top / "lib.py"])
    assert not errors
    return [m for _, m in found]


def results(modules: list[Module]) -> list[dict[str, object]]:
    return [asdict(r) for m in modules for r in prove(m, 5000)]


def test_several_processes_say_the_same(tmp_path: Path) -> None:
    write(tmp_path, {"app.py": APP, "lib.py": LIB})
    alone = results(project(tmp_path))
    modules = project(tmp_path)
    prove_ahead(modules, 5000, 2, None, patience=0)
    assert len(modules[0].project.runs) == 9 and not any(isinstance(r, ahead.Run) for r in modules[0].project.runs.values())
    assert results(modules) == alone
    assert {r["status"] for r in alone} == {"verified", "conditional", "not proved", "unsupported"}


def known(top: Path) -> set[str]:
    """What is remembered of this project. Everything is proved after that."""
    modules, memory = project(top), Memory()
    found = {f.node.name for m in modules for f in m.functions.values() if memory.recall(f)}
    modules = project(top)
    prove_ahead(modules, 5000, 1, memory)
    alone = project(top)
    assert results(modules) == results(alone)
    return found


def test_only_what_did_not_change_is_remembered(tmp_path: Path) -> None:
    write(tmp_path, {"app.py": APP, "lib.py": LIB})
    everything = {"low", "same", "use", "weak", "item", "back", "grown"}
    assert known(tmp_path) == set()
    assert known(tmp_path) == everything
    # Another line, another text, and the body of a function that is called make no difference to the others.
    write(tmp_path, {"app.py": "# more\n\n" + APP, "lib.py": LIB.replace("    return n\ndef wrong", "    m = n\n    return m\ndef wrong")})
    assert known(tmp_path) == everything - {"low"}
    # Its contract does.
    write(tmp_path, {"lib.py": LIB.replace("r == n)", "r >= n)")})
    assert known(tmp_path) == everything - {"low", "use"}
    # So does a default value of a class, and whether a list is a new one.
    write(tmp_path, {"lib.py": LIB.replace("count: int = 1", "count: int = 2").replace("return list(xs)", "return xs")})
    assert known(tmp_path) == everything - {"same", "item", "grown"}
    # And another meaning of a builtin.
    write(tmp_path, {"lib.py": LIB, "app.py": APP + "def len(x):\n    return 0\n"})
    assert "grown" not in known(tmp_path)


def test_another_checker_proves_again(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    write(tmp_path, {"app.py": APP, "lib.py": LIB})
    known(tmp_path)
    monkeypatch.setattr(ahead, "tools", lambda: "another version")
    assert known(tmp_path) == set()


def test_damaged_files_are_ignored(tmp_path: Path) -> None:
    write(tmp_path, {"app.py": APP, "lib.py": LIB})
    known(tmp_path)
    for i, file in enumerate(Memory().at.glob("??/*")):
        file.write_text(["", "[]", "{}", '{"calls": ["none"], "goals": 1, "ends": true}', '{"calls": 3}', "\0"][i % 6])
    assert known(tmp_path) == set()


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    write(tmp_path, {"app.py": APP, "lib.py": LIB})
    outputs = []
    for more in ([], [], ["--no-cache"], ["--jobs", "1"]):
        assert main(["check", str(tmp_path), *more]) == 1
        outputs.append(capsys.readouterr().out)
    assert len(set(outputs)) == 1
    # Nothing is written into the project.
    assert sorted(p.name for p in tmp_path.iterdir()) == ["app.py", "lib.py", "pyproject.toml"]
