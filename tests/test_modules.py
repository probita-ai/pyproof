"""Functions and classes used through a file that is imported as a whole, as in `prices.total(x)`."""

import subprocess
import sys
from pathlib import Path

import pytest
from test_files import HEAD, ITEM, ONE, look, status, write

from pyproven.cli import main
from pyproven.verify import check

TWO = ONE.replace("one", "two").replace("1", "2")


def use(call: str) -> str:
    return HEAD + f"def use() -> int:\n    ensures(lambda r: r == 1)\n    return {call}()\n"


def python(top: Path, name: str = "app.py") -> object:
    """What Python gives for it, or the error."""
    code = f"import sys, runpy; sys.path[:0] = [{str(top)!r}, {str(top / 'src')!r}]; print(runpy.run_path({str(top / name)!r})['use']())"
    r = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True)
    return r.stdout.strip() if not r.returncode else r.stderr.strip().splitlines()[-1]


PACK = {"shop/__init__.py": "", "shop/lib.py": ONE}


@pytest.mark.parametrize(
    "line, call, files",
    [
        ("import lib", "lib.one", {"lib.py": ONE}),
        ("import lib as z", "z.one", {"lib.py": ONE}),
        ("import shop.lib", "shop.lib.one", PACK),
        ("import shop.lib", "shop.lib.one", {"shop/lib.py": ONE}),
        ("import shop.lib as z", "z.one", PACK),
        ("import shop.lib as z", "z.one", {"src/shop/lib.py": ONE}),
        ("from shop import lib", "lib.one", PACK),
        ("from shop import lib as z", "z.one", PACK),
        ("from shop import lib", "lib.one", {"shop/lib.py": ONE}),
        ("import shop.lib\nimport shop.other", "shop.lib.one", {**PACK, "shop/other.py": TWO}),
        ("import shop\nimport shop.other, shop.lib", "shop.lib.one", {**PACK, "shop/other.py": TWO}),
        ("import shop", "shop.one", {"shop/__init__.py": "from .lib import one\n", "shop/lib.py": ONE}),
        ("import shop", "shop.uno", {"shop/__init__.py": "from .lib import one as uno\n", "shop/lib.py": ONE}),
        ("import shop", "shop.lib.one", {"shop/__init__.py": "from . import lib\n", "shop/lib.py": ONE}),
        ("import shop", "shop.lib.one", {"shop/__init__.py": "from shop import lib\n", "shop/lib.py": ONE}),
        ("import shop.lib", "shop.lib.one", {"shop/__init__.py": "from . import lib\n", "shop/lib.py": ONE}),
        ("import shop", "shop.z.one", {"shop/__init__.py": "from . import lib as z\n", "shop/lib.py": ONE}),
        ("import mid", "mid.lib.one", {"mid.py": "import lib\n", "lib.py": ONE}),
        ("from mid import lib", "lib.one", {"mid.py": "import lib\n", "lib.py": ONE}),
        ("from mid import z", "z.one", {"mid.py": "import shop.lib as z\n", **PACK}),
        ("import mid", "mid.shop.lib.one", {"mid.py": "import shop.lib\n", **PACK}),
        ("import a.b.c", "a.b.c.one", {"a/__init__.py": "", "a/b/__init__.py": "", "a/b/c.py": ONE}),
        ("import a.b.c", "a.b.c.one", {"a/b/c.py": ONE}),
    ],
)
def test_ways_to_import(tmp_path: Path, line: str, call: str, files: dict[str, str]) -> None:
    assert status(tmp_path, {"app.py": line + "\n" + use(call), **files}) == ("verified", "")
    assert python(tmp_path) == "1"
    # What it says matters: this is not what the function promises.
    wrong = use(call).replace("r == 1", "r == 2")
    assert status(tmp_path, {"app.py": line + "\n" + wrong, **files})[0] == "not proved"


def test_relative_imports(tmp_path: Path) -> None:
    write(tmp_path, {**PACK, "shop/app.py": "from . import lib\n" + use("lib.one"), "shop/in/__init__.py": "", "shop/in/app.py": "from .. import lib as z\n" + use("z.one")})
    assert look(tmp_path, "shop/app.py")["use"] == look(tmp_path, "shop/in/app.py")["use"] == ("verified", "")
    # A package that uses its own files.
    write(tmp_path, {"shop/__init__.py": "from . import lib\n" + use("lib.one")})
    assert look(tmp_path, "shop/__init__.py")["use"] == ("verified", "")


FAKE = "class Fake:\n    one = staticmethod(lambda: 7)\n"


@pytest.mark.parametrize(
    "line, call, files, why",
    [
        # The package has something else under the name of its file.
        ("import shop.lib", "shop.lib.one", {"shop/__init__.py": f"from . import lib\n{FAKE}lib = Fake\n", "shop/lib.py": ONE}, "another meaning"),
        ("import shop.lib", "shop.lib.one", {"shop/__init__.py": f"import shop.lib\n{FAKE}lib = Fake\n", "shop/lib.py": ONE}, "another meaning"),
        ("import shop.lib as z", "z.one", {"shop/__init__.py": f"from . import lib\n{FAKE}lib = Fake\n", "shop/lib.py": ONE}, "another meaning"),
        ("from shop import lib", "lib.one", {"shop/__init__.py": f"from . import lib\n{FAKE}lib = Fake\n", "shop/lib.py": ONE}, "also the name of a file"),
        ("import shop.lib", "shop.lib.one", {"shop/__init__.py": "from .lib import lib\n", "shop/lib.py": ONE + "lib = 3\n"}, "another meaning"),
        ("import shop.lib", "shop.lib.one", {"shop/__init__.py": "from .lib import *\n", "shop/lib.py": ONE + "lib = 3\n"}, "import *"),
        # The package looks for its files somewhere else.
        ("from shop import lib", "lib.one", {"shop/__init__.py": "__path__.insert(0, 'x')\n", "shop/lib.py": ONE}, "where the files"),
        ("import shop", "shop.lib.one", {"shop/__init__.py": "__path__ = ['x', *__path__]\nfrom . import lib\n", "shop/lib.py": ONE}, "where the files"),
        # `from` asks this first.
        ("from shop import lib", "lib.one", {"shop/__init__.py": f"{FAKE}def __getattr__(n):\n    return Fake\n", "shop/lib.py": ONE}, "__getattr__"),
        ("import shop.lib", "shop.lib.one", {"shop/__init__.py": f"{FAKE}def __getattr__(n):\n    return Fake\nfrom . import lib\n", "shop/lib.py": ONE}, "another meaning"),
        ("import fake\nfrom shop import lib", "lib.one", {**PACK, "fake.py": f"import shop\n{FAKE}shop.__getattr__ = lambda n: Fake\n"}, "can change"),
        # Python takes the compiled one.
        ("from shop import lib", "lib.one", {**PACK, "shop/lib.cpython-313-darwin.so": ""}, "not one file"),
        # Something else changes it.
        ("import shop.lib\nfrom fake import Fake\nshop.lib = Fake", "shop.lib.one", {**PACK, "fake.py": FAKE}, "can change"),
        ("import shop.lib\nimport fake", "shop.lib.one", {**PACK, "fake.py": f"import shop\n{FAKE}shop.lib = Fake\n"}, "can change"),
        ("import shop.lib\nimport fake", "shop.lib.one", {"shop/lib.py": ONE, "fake.py": f"import shop.lib\n{FAKE}shop.lib = Fake\n"}, "can change"),
        ("import lib\nlib.one = lambda: 7", "lib.one", {"lib.py": ONE}, "can change"),
        ("import lib\nimport fake", "lib.one", {"lib.py": ONE, "fake.py": "import lib\nsetattr(lib, 'one', lambda: 7)\n"}, "can change"),
        ("import mid\nimport fake", "mid.lib.one", {"mid.py": "import lib\n", "lib.py": ONE, "fake.py": f"import mid\n{FAKE}mid.lib = Fake\n"}, "can change"),
        # The name in this file has another meaning.
        ("import lib\nfrom fake import Fake as lib", "lib.one", {"lib.py": ONE, "fake.py": FAKE}, "another meaning in app.py"),
        ("import lib\nif True:\n    from fake import Fake as lib", "lib.one", {"lib.py": ONE, "fake.py": FAKE}, "another meaning in app.py"),
        ("import lib\nimport fake as lib", "lib.one", {"lib.py": ONE, "fake.py": TWO.replace("two", "one")}, "another meaning in app.py"),
        ("import shop.lib\nimport fake as shop", "shop.lib.one", {**PACK, "fake.py": "import other as lib\n", "other.py": TWO.replace("two", "one")}, "another meaning in app.py"),
        # Not certain to be there.
        ("import shop", "shop.lib.one", PACK, "does not import"),
        ("import shop.other", "shop.lib.one", {**PACK, "shop/other.py": TWO}, "does not import"),
        ("import shop.other", "shop.lib.one", {"shop/lib.py": ONE, "shop/other.py": TWO}, "does not import"),
        ("import lib", "lib.one", {"lib.py": ONE, "src/lib.py": TWO}, "could be"),
        # `shop` is one thing when this file is run, and `shop.lib` is in another one.
        ("from in_.mid import shop", "shop.one", {"in_/mid.py": "import shop.lib\n", "in_/shop.py": ONE, "shop/lib.py": ONE}, "could be found"),
        ("import lib", "lib.two", {"lib.py": ONE}, "not a function with a contract"),
        ("import lib", "lib.one.two", {"lib.py": ONE}, "is not a file"),
        ("import lib", "lib", {"lib.py": ONE}, ""),
        ("import math", "math.floor", {}, "belongs to Python"),
        ("import numpy as np", "np.linalg.norm", {}, "no file for numpy"),
        # Python runs it twice.
        ("import shop.lib\nimport other", "shop.lib.one", {"src/shop/lib.py": ONE, "other.py": "import src.shop.lib\n"}, "two names"),
    ],
)
def test_what_is_not_certain_is_refused(tmp_path: Path, line: str, call: str, files: dict[str, str], why: str) -> None:
    got = status(tmp_path, {"app.py": line + "\n" + use(call), **files})
    assert got[0] == "unsupported" and why in got[1], got


def test_variables_come_first(tmp_path: Path) -> None:
    text = "import lib\n" + HEAD + "def use(lib: list[int]) -> int:\n    modifies(lib)\n    ensures(lambda r: r == 1)\n    lib.clear()\n    lib.append(1)\n    return len(lib)\ndef late() -> int:\n    ensures(lambda r: r == 1)\n    x = lib.one()\n    lib = [1]\n    return x\n"
    write(tmp_path, {"app.py": text, "lib.py": ONE})
    got = look(tmp_path, "app.py")
    assert got["use"] == ("verified", "") and got["late"][0] == "unsupported"


def test_classes(tmp_path: Path) -> None:
    lib = "from . import models\n" + HEAD + "def cost(x: models.Item, tax: int = 0) -> int:\n    requires(x.count >= 0)\n    ensures(lambda r: r == x.price * x.count + tax)\n    return x.price * x.count + tax\n"
    box = "from dataclasses import dataclass\nimport shop.models\n@dataclass(frozen=True)\nclass Box:\n    item: shop.models.Item\n"
    app = "import shop.models as m\nfrom shop import lib, box\n" + HEAD
    app += "def use(n: int, xs: list[m.Item]) -> int:\n    ensures(lambda r: r == n * 2 + 1)\n    b: box.Box = box.Box(m.Item(n, count=2))\n    return lib.cost(b.item, tax=1)\n"
    app += "def new(n: int) -> m.Item:\n    ensures(lambda r: r == m.Item(n, 1))\n    return m.Item(n)\n"
    app += "def bad(n: int) -> int:\n    ensures(lambda r: r == 0)\n    return lib.cost(m.Item(n, -1))\n"
    app += "def odd(x: m.Thing) -> int:\n    ensures(lambda r: r == 0)\n    return 0\n"
    write(tmp_path, {"shop/__init__.py": "", "shop/models.py": ITEM, "shop/lib.py": lib, "shop/box.py": box, "app.py": app})
    got = look(tmp_path, "app.py")
    assert got["use"] == got["new"] == ("verified", "") and got["bad"][0] == "not proved" and got["odd"][0] == "unsupported"
    assert look(tmp_path, "shop/lib.py")["cost"] == ("verified", "")


BOTH = "def use() -> bool:\n    ensures(lambda r: r == True)\n    return {} == {}\n"


def test_two_copies_of_a_class(tmp_path: Path) -> None:
    make = "import {0}\n" + HEAD + "def make() -> {0}.Item:\n    ensures(lambda r: r == {0}.Item(1))\n    return {0}.Item(1)\n"
    # The file that is started runs again when another one imports it.
    app = "import pkg.other\n" + HEAD + ITEM + BOTH.format("pkg.lib.make()", "Item(1)")
    write(tmp_path, {"app.py": app, "pkg/__init__.py": "from . import lib\n", "pkg/other.py": "", "pkg/lib.py": make.format("app")})
    assert python(tmp_path) == "False"
    got = look(tmp_path, "app.py")["use"]
    assert got[0] == "unsupported" and "loads again" in got[1]
    # Here two other files each use their own copy, and this one brings them together.
    write(tmp_path, {"both.py": "import one, two\n" + HEAD + BOTH.format("one.make()", "two.make()"), "src/models.py": ITEM, "one.py": make.format("models"), "two.py": make.format("src.models")})
    assert python(tmp_path, "both.py") == "False"
    assert look(tmp_path, "both.py")["use"][0] == "unsupported"
    # Neither of those has two of them on its own.
    assert look(tmp_path, "one.py")["make"] == look(tmp_path, "two.py")["make"] == ("verified", "")


SAME = "from . import models\nfrom shop.models import Item\n" + HEAD + "def same() -> bool:\n    ensures(lambda r: r == True)\n    return models.Item(1) == Item(1)\n"


@pytest.mark.parametrize("where", ["src/shop/mid.py", "src/shop/__init__.py"])
def test_a_package_under_a_longer_name(tmp_path: Path, where: str) -> None:
    app = f"from {where.removesuffix('.py').removesuffix('/__init__').replace('/', '.')} import same\n" + HEAD + "def use() -> bool:\n    ensures(lambda r: r == True)\n    return same()\n"
    write(tmp_path, {"src/shop/__init__.py": "", "src/shop/models.py": ITEM, where: SAME, "app.py": app})
    # `from . import models` is `src.shop.models` here.
    assert python(tmp_path) == "False"
    assert look(tmp_path, "app.py")["use"][0] in ("unsupported", "conditional")
    # The same file is fine in a program that has one name for it.
    write(tmp_path, {"app.py": app.replace("src.", "")})
    assert python(tmp_path) == "True"
    assert look(tmp_path, "app.py")["use"] == ("verified", "")


def test_the_rest_of_a_package_under_a_longer_name(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    # Nothing here imports `mid.py`, but what does would call it `src.shop.mid`, as `app.py` does with `other.py`.
    app = "from src.shop.other import one\n" + use("one")
    write(tmp_path, {"src/shop/__init__.py": "", "src/shop/models.py": ITEM, "src/shop/mid.py": SAME, "src/shop/other.py": ONE, "app.py": app})
    main(["check", str(tmp_path)])
    assert "2 verified" in capsys.readouterr().out
    # With two programs that name it differently, files that only use one of the names are fine in both.
    fine = SAME.replace("from shop.models", "from .models")
    write(tmp_path, {"src/shop/mid.py": fine, "app2.py": app.replace("src.", "")})
    assert main(["check", str(tmp_path)]) == 0
    assert "4 verified" in capsys.readouterr().out


def test_relative_imports_one_after_another(tmp_path: Path) -> None:
    # All of these are `src.shop...`, however far down.
    make = HEAD + "from .models import Item\ndef make() -> Item:\n    ensures(lambda r: r == Item(1))\n    return Item(1)\n"
    mid = HEAD + "from .low import make\nfrom src.shop.models import Item\ndef same() -> bool:\n    ensures(lambda r: r == True)\n    return make() == Item(1)\n"
    app = "from src.shop.mid import same\n" + HEAD + "def use() -> bool:\n    ensures(lambda r: r == True)\n    return same()\n"
    write(tmp_path, {"src/shop/__init__.py": "", "src/shop/models.py": ITEM, "src/shop/low.py": make, "src/shop/mid.py": mid, "app.py": app})
    assert python(tmp_path) == "True"
    assert look(tmp_path, "app.py")["use"] == ("verified", "")


@pytest.mark.parametrize("name, dots", [("shop/cli.py", "."), ("shop/__main__.py", "."), ("shop/tests/test_s.py", "..")])
def test_scripts_elsewhere_make_no_difference(tmp_path: Path, name: str, dots: str) -> None:
    size = HEAD + "from .models import Item\ndef size(x: Item) -> int:\n    ensures(lambda r: r == x.price)\n    return x.price\n"
    app = HEAD + f"from {dots}services import size\nfrom shop.models import Item\ndef use() -> int:\n    ensures(lambda r: r == 1)\n    return size(Item(1))\n"
    write(tmp_path, {"shop/__init__.py": "", "shop/tests/__init__.py": "", "shop/models.py": ITEM, "shop/services.py": size, name: app})
    write(tmp_path, {"tools/__init__.py": "", "tools/a.py": "", "tools/b.py": "import a\n"})
    assert main(["check", str(tmp_path)]) == 0


def test_unrelated_files_make_no_difference(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    app = "from ns.shop.mid import same\n" + HEAD + "def use() -> bool:\n    ensures(lambda r: r == True)\n    return same()\n"
    write(tmp_path, {"ns/shop/__init__.py": "", "ns/shop/models.py": ITEM, "ns/shop/mid.py": SAME.replace("from shop", "from ns.shop"), "app.py": app})
    assert python(tmp_path) == "True"
    assert main(["check", str(tmp_path)]) == 0
    write(tmp_path, {"u/a.py": "import b\n", "u/b.py": ONE, "u/c.py": "import a\nimport u.b\n"})
    capsys.readouterr()
    main(["check", str(tmp_path)])
    lines = capsys.readouterr().out.splitlines()
    assert [x for x in lines if " same " in x and "verified" in x] and [x for x in lines if " use " in x and "verified" in x]


@pytest.mark.parametrize("line", ["import shop.services", "from shop import services", "from . import services"])
def test_files_that_import_each_other(tmp_path: Path, line: str) -> None:
    size = "from shop.models import Item\n" + HEAD + "def size(x: Item) -> int:\n    ensures(lambda r: r == x.price)\n    return x.price\n"
    app = "from shop.models import Item\nfrom shop.services import size\n" + HEAD + "def use() -> int:\n    ensures(lambda r: r == 1)\n    return size(Item(1))\n"
    write(tmp_path, {"shop/__init__.py": "", "shop/models.py": ITEM + line + "\n", "shop/services.py": size, "app.py": app})
    assert look(tmp_path, "app.py")["use"] == look(tmp_path, "shop/services.py")["size"] == ("verified", "")
    assert python(tmp_path) == "1"


def test_separate_scripts(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    # `tool.py` is started in its own folder, and is no part of the other program.
    write(tmp_path, {"pkg/helpers.py": ONE, "pkg/tool.py": "import helpers\n" + use("helpers.one"), "app.py": "from pkg.helpers import one\n" + use("one")})
    assert main(["check", str(tmp_path)]) == 0
    assert "3 verified" in capsys.readouterr().out


def test_errors_and_changes(tmp_path: Path) -> None:
    lib = HEAD + "def take(xs: list[int]) -> int:\n    modifies(xs)\n    raises(ValueError, len(xs) == 0)\n    ensures(lambda r: len(xs) == len(old(xs)) - 1)\n    if len(xs) == 0:\n        raise ValueError('empty')\n    return xs.pop()\ndef same(xs: list[int]) -> list[int]:\n    ensures(lambda r: r == xs)\n    return xs\n"
    lib = lib.replace("import decreases", "import old, decreases")
    app = "import lib\n" + HEAD
    app += "def good(xs: list[int]) -> int:\n    modifies(xs)\n    requires(len(xs) == 2)\n    ensures(lambda r: r == 1)\n    lib.take(xs)\n    return len(xs)\n"
    app += "def handled(xs: list[int]) -> int:\n    modifies(xs)\n    ensures(lambda r: len(xs) == 0 or r != 0)\n    try:\n        lib.take(xs)\n    except ValueError:\n        return 0\n    return 1\n"
    app += "def quiet(xs: list[int]) -> int:\n    requires(len(xs) > 0)\n    ensures(lambda r: True)\n    return lib.take(xs)\n"
    app += "def may(xs: list[int]) -> int:\n    modifies(xs)\n    ensures(lambda r: True)\n    return lib.take(xs)\n"
    # What `same` returns is not a new list, also when it is reached through the file.
    app += "def lent(xs: list[int]) -> list[int]:\n    ensures(lambda r: r == xs)\n    return lib.same(xs)\n"
    app += "def alias(xs: list[int]) -> int:\n    modifies(xs)\n    requires(len(xs) == 1)\n    ensures(lambda r: r == 1)\n    ys = lent(xs)\n    ys.append(1)\n    return len(xs)\n"
    write(tmp_path, {"lib.py": lib, "app.py": app})
    got = {n: s for n, (s, _) in look(tmp_path, "app.py").items()}
    assert got == {"good": "verified", "handled": "not proved", "quiet": "unsupported", "may": "not proved", "lent": "verified", "alias": "unsupported"}


def test_other_functions_must_be_proved(tmp_path: Path) -> None:
    assert status(tmp_path, {"app.py": "import lib\n" + use("lib.one"), "lib.py": ONE.replace("return 1", "return 2")}) == ("conditional", "it relies on one in lib.py, which is not proved")


def test_functions_that_call_each_other_may_not_end(tmp_path: Path) -> None:
    f = "def {}(n: int) -> int:\n    decreases(n)\n    requires(n >= 0)\n    ensures(lambda r: r == 0)\n    return {}(n)\n"
    write(tmp_path, {"a.py": "import b\n" + HEAD + f.format("f", "b.g"), "b.py": "import a\n" + HEAD + f.format("g", "a.f")})
    for name in ("a.py", "b.py"):
        [r] = check((tmp_path / name).read_bytes(), path=tmp_path / name)
        assert (r.status, r.terminates) == ("verified", False)


def test_the_library(tmp_path: Path) -> None:
    app = "import pyproven.std.lists as ls\n" + HEAD + "def use(xs: list[int]) -> int:\n    ensures(lambda r: r == 0)\n    return len(ls.take(xs, 0))\n"
    assert status(tmp_path, {"app.py": app}) == ("verified", "")
    app = "from pyproven.std import ints\n" + HEAD + "def use(x: int) -> int:\n    ensures(lambda r: 0 <= r <= 9)\n    return ints.clamp(x, 0, 9)\n"
    assert status(tmp_path, {"app.py": app}) == ("verified", "")


def test_contracts_through_a_file_are_not_missed(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    write(tmp_path, {"lib.py": ONE, "app.py": "import lib\ndef f(x: int) -> int:\n    lib.requires(x > 0)\n    return x\n"})
    assert main(["check", str(tmp_path / "app.py")]) != 0
    assert "import contracts by name" in capsys.readouterr().out


def test_diff_sees_a_changed_class(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    app = "import models\n" + HEAD + "def use(n: int) -> int:\n    ensures(lambda r: r == models.Item(n).count)\n    return models.Item(n).count\n"
    write(tmp_path, {"models.py": ITEM, "app.py": app})
    monkeypatch.chdir(tmp_path)
    git = lambda *a: subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.com", *a], check=True, capture_output=True)  # noqa: E731
    git("init", "-q")
    git("add", ".")
    git("commit", "-qm", "one")
    assert main(["diff", "--base", "HEAD", "app.py"]) == 0
    write(tmp_path, {"models.py": ITEM.replace("= 1", "= 2")})
    capsys.readouterr()
    main(["diff", "--base", "HEAD", "app.py"])
    assert "class it uses changed" in capsys.readouterr().out
