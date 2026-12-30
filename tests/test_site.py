import importlib.util
import re
from pathlib import Path

import pytest

from pyproven.cli import main
from pyproven.verify import check

spec = importlib.util.spec_from_file_location("site_script", Path(__file__).parent.parent / "scripts" / "site.py")
assert spec and spec.loader
site = importlib.util.module_from_spec(spec)
spec.loader.exec_module(site)


def test_examples_on_the_site(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    for name, source in site.GOOD.items():
        assert [r.status for r in check(source)] == ["verified"], name
    monkeypatch.chdir(tmp_path)
    Path("app.py").write_text(site.BAD)
    assert main(["check", "app.py"]) == 1
    assert capsys.readouterr().out.startswith(site.BAD_OUTPUT + "\n")


def test_page_is_whole() -> None:
    page = site.page()
    ids = re.findall(r' id="([^"]+)"', page)
    assert len(ids) == len(set(ids))
    assert set(re.findall(r'href="#([^"]+)"', page)) <= set(ids)
    assert {f.name for g in site.GROUPS for f in site.functions(g)} == set(site.EXAMPLES)


def test_the_examples_in_the_readme() -> None:
    text = (Path(__file__).parent.parent / "README.md").read_text()
    blocks = [b for b in re.findall(r"^```python\n(.*?)^```$", text, flags=re.S | re.M) if "ensures(" in b and "from shop" not in b]
    assert len(blocks) >= 6
    for b in blocks:
        assert {r.status for r in check(b)} == {"verified"}, b
