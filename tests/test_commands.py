import json
import subprocess
from pathlib import Path

import pytest

from pyproven.audit import audit
from pyproven.cli import main
from pyproven.diff import compare

HEAD = "from pyproven import decreases, ensures, invariant, modifies, old, raises, requires\n"
F = "def f(n: int) -> int:\n    requires(n > 0)\n    ensures(lambda r: r > n)\n    return n + 1\n"


def status(before: str, now: str) -> str:
    return compare((HEAD + before).encode(), (HEAD + now).encode(), 3000)[0].status


def test_diff() -> None:
    assert status(F, F) == "ok"
    assert status(F, F.replace("r > n", "n < r and r != n")) == "ok"
    assert status(F, F.replace("n > 0", "n > -5").replace("r > n", "r == n + 1")) == "ok"
    assert status(F, F.replace("n > 0", "n > 1")) == "weaker"
    assert status(F, F.replace("r > n", "r >= n")) == "weaker"
    assert status(F, "def f(n: int) -> int:\n    return n + 1\n") == "weaker"
    assert status(F, F.replace("n: int", "n: int, m: int = 0")) == "review"
    loop = "def f(n: int) -> int:\n    ensures(lambda r: r == 0)\n    while n > 0:\n        decreases(n)\n        n -= 1\n    return 0\n"
    assert status(loop, loop.replace("        decreases(n)\n", "")) == "weaker"


def test_diff_of_changes_and_errors() -> None:
    one = "def f(xs: list[int]) -> None:\n    modifies(xs)\n    ensures(lambda: len(xs) == len(old(xs)) + 1)\n    xs.append(1)\n"
    assert status(one, one) == "ok"
    assert status(one, one.replace("== len(old(xs)) + 1", "> 0")) == "weaker"
    copy = "def f(xs: list[int]) -> list[int]:\n    ensures(lambda r: r == xs)\n    return list(xs)\n"
    assert status(copy, copy) == "ok"
    assert status(copy, copy.replace("list(xs)", "xs")) == "weaker"
    root = "def f(n: int) -> int:\n    raises(ValueError, n < 0)\n    ensures(lambda r: r == n)\n    if n < 0:\n        raise ValueError\n    return n\n"
    assert status(root, root) == "ok"
    assert status(root, root.replace("n < 0", "n <= 0")) == "weaker"
    assert status(root, root.replace("n < 0", "n < -1")) == "weaker"
    assert status(root, root.replace("    raises(ValueError, n < 0)\n", "")) == "weaker"


def test_audit() -> None:
    weak = audit(HEAD + "def pick(a: int, b: int) -> int:\n    ensures(lambda r: r == a or r == b)\n    if a > b:\n        return a\n    return b\n")[0]
    assert (weak.tried, weak.harmless, len(weak.survivors)) == (2, 1, 1) and weak.survivors[0].example
    strong = audit(HEAD + "def pick(a: int, b: int) -> int:\n    ensures(lambda r: (r == a or r == b) and r >= a and r >= b)\n    if a > b:\n        return a\n    return b\n")[0]
    assert strong.survivors == []
    with pytest.raises(ValueError, match="everything is proved"):
        audit(HEAD + "def f(n: int) -> int:\n    ensures(lambda r: r > n)\n    return n\n")


def test_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    def git(*args: str) -> None:
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=tmp_path, check=True, capture_output=True)

    monkeypatch.setenv("GITHUB_WORKSPACE", str(tmp_path))
    file = tmp_path / "a.py"
    file.write_text(HEAD + F)
    git("init", "-q")
    git("add", "a.py")
    git("commit", "-qm", "one")
    assert main(["diff", str(tmp_path), "--base", "HEAD"]) == 0
    file.write_text(HEAD + F.replace("r > n", "r >= n"))
    assert main(["diff", str(tmp_path), "--base", "HEAD", "--github"]) == 1
    assert "::error file=a.py,line=2,title=pyproven::f: it no longer promises this: r > n" in capsys.readouterr().out
    file.unlink()
    assert main(["diff", str(tmp_path), "--base", "HEAD"]) == 1
    assert main(["diff", str(tmp_path), "--base", "nothing"]) == 1
    file.write_text(HEAD + "def f(n: int) -> int:\n    ensures(lambda r: r > n)\n    return n\n")
    capsys.readouterr()
    assert main(["check", str(file), "--github"]) == 1
    assert "::error file=a.py,line=3,title=pyproven::f: ensures: r > n. counterexample: n = 0, result = 0" in capsys.readouterr().out
    assert main(["audit", str(file)]) == 1


def test_diff_is_not_fooled() -> None:
    root = "def f(n: int) -> int:\n    raises(ValueError, n < 0)\n    ensures(lambda r: r == n)\n    if n < 0:\n        raise ValueError\n    return n\n"
    other = root.replace("    ensures", "    raises(TypeError, n < 0)\n    ensures").replace("raise ValueError", "raise TypeError")
    assert status(root, other) != "ok"
    loop = "def f(n: int) -> int:\n    ensures(lambda r: r == 0)\n    while n > 0:\n        decreases(n)\n        n -= 1\n    return 0\n"
    method = "class C:\n    def f(self) -> None:\n        requires(True)\n"
    assert status(loop, loop.replace("        decreases(n)\n", "") + method) == "weaker"
    assert status(F, F.replace("    ensures", "    requires(100 // (n - 5) != 1000)\n    ensures")) != "ok"
    with pytest.raises(SyntaxError):
        status(F, F + "return 1\n")


def test_audit_does_not_guess() -> None:
    a = audit(HEAD + "def two(s: set[int]) -> int:\n    requires(1 in s and 2 in s)\n    ensures(lambda r: r >= 0)\n    if len(s) >= 2:\n        return 1\n    return 0\n")[0]
    assert not any("s = ?" in str(x.example) or x.example.get("s") == "?" for x in a.survivors)
    b = audit(HEAD + "def f(d: dict[int, int]) -> dict[int, int]:\n    ensures(lambda r: 1 in r)\n    e = {1: 0, 2: 0}\n    e.pop(1)\n    e[1] = 0\n    return e\n")[0]
    assert b.harmless == 0
    c = audit(HEAD + "def f(xs: list[int]) -> list[int]:\n    ensures(lambda r: r == xs)\n    if True:\n        return list(xs)\n    return xs\n")[0]
    assert c.harmless == 0


def test_odd_paths(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "x\n::add-mask::y.py"
    file.write_text(HEAD + "def f(n: int) -> int:\n    ensures(lambda r: r > n)\n    return n\n")
    assert main(["check", str(file), "--github"]) == 1
    assert not any(line.startswith("::add-mask") for line in capsys.readouterr().out.splitlines())
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "commit", "-q", "--allow-empty", "-m", "x"], cwd=tmp_path, check=True)
    assert main(["diff", str(tmp_path / "typo"), "--base", "HEAD"]) == 1


def test_diff_needs_a_proof() -> None:
    assert status(F, F.replace("n + 1", "int(n) + 1")) == "review"
    assert status(F, F.replace("n + 1", "g(n)") + "def g(n: int) -> int:\n    ensures(lambda r: r > n)\n    return n\n") == "review"


def test_audit_looks_at_what_an_error_leaves() -> None:
    a = audit(HEAD + "def f(xs: list[int], n: int) -> None:\n    modifies(xs)\n    raises(ValueError, n < 0)\n    ensures(lambda: n >= 0)\n    if n < 0:\n        xs.append(7)\n        raise ValueError\n")[0]
    assert a.harmless == 0


def test_messages_stay_on_one_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "a.py"
    file.write_text(HEAD + 'def f(x: list[f"{x:\\r::stop-commands::t\\r}"]) -> int:\n    ensures(lambda r: r == 0)\n    return 0\n')
    assert main(["check", str(file), "--github"]) == 1
    assert "\r" not in capsys.readouterr().out
    file.write_text(HEAD + 'def f(x: list[f"{x:\\n::stop-commands::t\\n}"]) -> int:\n    ensures(lambda r: r == 0)\n    return 0\n')
    assert main(["check", str(file), "--github"]) == 1
    assert not any(x.startswith("::stop") for x in capsys.readouterr().out.splitlines())


def test_paths_and_texts_are_not_commands(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.chdir(tmp_path)
    folder = Path("::stop-commands::tok")
    folder.mkdir()
    (folder / "a.py").write_text(HEAD + "def f(r: str) -> str:\n    ensures(lambda r: r == '##[stop-commands]z')\n    return r.y\ndef g(r: str) -> str:\n    ensures(lambda r: r == '##[stop-commands]z')\n    return r\n")
    assert main(["check", str(folder), "--github"]) == 1
    out = capsys.readouterr().out
    assert "##[" not in out and not any(x.strip().startswith("::") and not x.startswith("::error file=") for x in out.splitlines())
    assert main(["check", str(folder)]) == 1
    assert "##[" in capsys.readouterr().out or "GITHUB_ACTIONS" in __import__("os").environ


def test_nothing_is_weaker_than_itself() -> None:
    root = Path(__file__).parent.parent
    files = [*(root / "examples").glob("*.py"), *(root / "src" / "pyproven" / "std").glob("*.py")]
    found = [c for f in files for c in compare(f.read_bytes(), f.read_bytes(), 5000, f)]
    assert len(found) >= 55
    assert [(c.name, c.findings) for c in found if c.status != "ok"] == []


def test_diff_when_errors_need_more() -> None:
    root = "def f(n: int, m: int) -> int:\n    raises(ValueError, n < 0)\n    ensures(lambda r: r == n)\n    if n < 0:\n        raise ValueError\n    return n\n"
    for more in ("n >= 0", "n >= 0 or m > 0"):
        found = compare((HEAD + root).encode(), (HEAD + root.replace("    raises", f"    requires({more})\n    raises")).encode(), 3000)[0]
        assert found.status == "weaker" and found.findings[0].message == f"it now needs more from its callers: {more}"
    both = root.replace("    raises", "    requires(m > 0)\n    raises")
    assert status(both, both) == "ok"
    assert status(both, both.replace("m > 0", "m > -3")) == "ok"


def test_deep_files() -> None:
    deep = F.replace("n > 0", "n > 0" + " + 1" * 5000)
    with pytest.raises(ValueError, match="too deeply nested"):
        status(deep, deep)
    with pytest.raises(ValueError, match="too deeply nested"):
        audit(HEAD + deep)


def test_a_json_report_stays_json(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    file = tmp_path / "a.py"
    file.write_text(HEAD + "def f(n: int) -> int:\n    ensures(lambda r: r > n)\n    return n\n")
    assert main(["audit", str(file), "--json"]) == 1
    said = json.loads(capsys.readouterr().out)
    assert not said["ok"] and said["functions"] == [] and "f is not" in said["errors"][0]
    assert main(["check", str(file), "--json", "--github"]) == 1
    both = capsys.readouterr()
    assert not json.loads(both.out)["ok"]
    assert "::error file=" in both.err and "line=3,title=pyproven::f: ensures: r > n" in both.err
    # A file that cannot be read is marked as well.
    file.write_text("def f(:\n")
    assert main(["check", str(file), "--github"]) == 1
    assert "::error file=" in capsys.readouterr().out


def test_diff_of_a_with(tmp_path: Path) -> None:
    lock = """from dataclasses import dataclass
@dataclass
class Lock:
    held: bool = False

    def __enter__(self) -> "Lock":
        modifies(self)
        ensures(lambda r: self.held)
        self.held = True
        return self

    def __exit__(self, kind, error, trace) -> None:
        modifies(self)
        ensures(lambda: not self.held)
        self.held = False
"""
    source = (HEAD + lock).encode()
    assert [c.status for c in compare(source, source, 3000)] == ["ok", "ok"]
    weak = source.replace(b"lambda: not self.held", b"lambda: self.held == False or True")
    assert "ok" not in [c.status for c in compare(source, weak, 3000)][1:]
