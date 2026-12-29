"""Functions and classes from other files."""

import subprocess
from pathlib import Path

import pytest

from pyproven.cli import main
from pyproven.verify import check

HEAD = "from pyproven import decreases, ensures, modifies, raises, requires\n"
ONE = HEAD + "def one() -> int:\n    ensures(lambda r: r == 1)\n    return 1\n"
USE = HEAD + "def use() -> int:\n    ensures(lambda r: r == 1)\n    return one()\n"
ITEM = "from dataclasses import dataclass\n@dataclass(frozen=True)\nclass Item:\n    price: int\n    count: int = 1\n"


def write(top: Path, files: dict[str, str]) -> None:
    for name, text in {"pyproject.toml": "", **files}.items():
        (top / name).parent.mkdir(parents=True, exist_ok=True)
        (top / name).write_text(text)


def look(top: Path, name: str) -> dict[str, tuple[str, str]]:
    return {r.name: (r.status, r.message or "") for r in check((top / name).read_bytes(), 3000, path=top / name)}


def status(top: Path, files: dict[str, str], name: str = "app.py") -> tuple[str, str]:
    write(top, files)
    return look(top, name)["use"]


@pytest.mark.parametrize(
    "line, where",
    [
        ("from lib import one", "lib.py"),
        ("from .lib import one", "lib.py"),
        ("from lib import two as one", "lib.py"),
        ("from shop.lib import one", "shop/lib.py"),
        ("from shop.lib import one", "src/shop/lib.py"),
        ("from shop import one", "shop/__init__.py"),
    ],
)
def test_finding_files(tmp_path: Path, line: str, where: str) -> None:
    text = ONE.replace("def one", "def two") if "two" in line else ONE
    assert status(tmp_path, {"app.py": line + "\n" + USE, where: text}) == ("verified", "")


def test_from_deeper_files(tmp_path: Path) -> None:
    write(tmp_path, {"a/__init__.py": "from .b.c import one as uno\n", "a/b/__init__.py": "", "a/b/c.py": ONE, "a/d/__init__.py": ""})
    write(tmp_path, {"a/d/e.py": "from ..b.c import one\n" + USE, "a/d/f.py": "from ... import x\nfrom a import uno as one\n" + USE, "a/d/g.py": "from a.b.c import one\n" + USE})
    assert [look(tmp_path, f"a/d/{x}.py")["use"] for x in "efg"] == [("verified", "")] * 3


@pytest.mark.parametrize(
    "files, why",
    [
        # Which file it is depends on how the program is started.
        ({"in/app.py": "from lib import one\n" + USE, "in/lib.py": ONE, "lib.py": ONE}, "could be"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": ONE, "lib/__init__.py": ONE}, "could be"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": ONE, "lib.cpython-313-darwin.so": ""}, "could be"),
        ({"in/app.py": "from Lib import one\n" + USE, "lib.py": ONE}, "no file"),
        ({"in/app.py": "from math import one\n" + USE, "in/math.py": ONE}, "belongs to Python"),
        ({"in/app.py": "from lib import one\n" + USE}, "no file"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": "def one() -> int:\n    return 2\n"}, "not a function with a contract"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": "def one(:\n"}, "cannot be read"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": ONE + "one = 3\n"}, "more than once"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": "from os import *\n" + ONE}, "import *"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": ONE + "one.__code__ = 1\n"}, "can change"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": "from other import one\none = 2\n", "other.py": ONE}, "another meaning in lib.py"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": "from app2 import one\n", "app2.py": "from lib import one\n"}, "from each other"),
        ({"in/app.py": "from lib import one\n" + USE, "lib.py": "from in.app import one\n".replace("in.", "in_.")}, "no file"),
        # The file replaces the function when something imports it.
        ({"in/app.py": "from lib import one\n" + USE, "lib/__init__.py": ONE, "lib/one.py": ""}, "also the name of a file"),
        # Changing what is in the other file.
        ({"in/app.py": "import lib\nfrom lib import one\nlib.one = 3\n" + USE, "lib.py": ONE}, "can change"),
        ({"in/app.py": "from lib import one\ndef f():\n    import lib as z\n    z.one = 3\n" + USE, "lib.py": ONE}, "can change"),
        ({"in/app.py": "from shop.lib import one\nfrom shop import lib\nsetattr(lib, 'one', 3)\n" + USE, "shop/lib.py": ONE}, "can change"),
    ],
)
def test_what_is_not_certain_is_refused(tmp_path: Path, files: dict[str, str], why: str) -> None:
    got = status(tmp_path, files, "in/app.py")
    assert got[0] == "unsupported" and why in got[1], got


def test_only_certain_imports(tmp_path: Path) -> None:
    for line in ("try:\n    from lib import one\nexcept ImportError:\n    pass\n", "import lib\n"):
        assert status(tmp_path, {"app.py": line + USE, "lib.py": ONE})[0] == "unsupported"
    # Setting something in a module of Python is no reason to refuse.
    assert status(tmp_path, {"app.py": "import sys\nsys.tracebacklimit = 0\nfrom lib import one\n" + USE, "lib.py": ONE})[0] == "verified"


def test_other_functions_must_be_proved(tmp_path: Path) -> None:
    wrong = ONE.replace("return 1", "return 2")
    assert status(tmp_path, {"app.py": "from mid import one\n" + USE, "mid.py": "from low import one\n", "low.py": wrong}) == ("conditional", "it relies on one in low.py, which is not proved")
    low = HEAD + "def low() -> int:\n    ensures(lambda r: r == 1)\n    return 2\n"
    mid = "from low import low\n" + ONE.replace("return 1", "return low()")
    assert status(tmp_path, {"app.py": "from mid import one\n" + USE, "mid.py": mid, "low.py": low})[0] == "conditional"


def test_functions_that_call_each_other_may_not_end(tmp_path: Path) -> None:
    f = "def {}(n: int) -> int:\n    decreases(n)\n    requires(n >= 0)\n    ensures(lambda r: r == 0)\n    return {}(n)\n"
    write(tmp_path, {"a.py": "from b import g\n" + HEAD + f.format("f", "g"), "b.py": "from a import f\n" + HEAD + f.format("g", "f")})
    for name in ("a.py", "b.py"):
        [r] = check((tmp_path / name).read_bytes(), path=tmp_path / name)
        assert (r.status, r.terminates) == ("verified", False)


def test_a_result_that_is_not_new_across_files(tmp_path: Path) -> None:
    # Each looks as if it returns a new list for as long as the other one is taken to.
    a = "from b import g\n" + HEAD + "def f(xs: list[int], n: int) -> list[int]:\n    ensures(lambda r: r == xs)\n    return xs if n == 0 else g(xs, n)\n"
    b = "from a import f\n" + HEAD + "def g(xs: list[int], n: int) -> list[int]:\n    ensures(lambda r: r == xs)\n    return f(xs, 0) if n > 0 else list(xs)\n"
    use = HEAD + "def use(xs: list[int]) -> int:\n    modifies(xs)\n    requires(len(xs) == 1)\n    ensures(lambda r: r == 1)\n    ys = {}(xs, 1)\n    ys.append(1)\n    return len(xs)\n"
    write(tmp_path, {"a.py": a, "b.py": b, "u.py": "from a import f\n" + use.format("f"), "v.py": "from b import g\n" + use.format("g")})
    assert look(tmp_path, "u.py")["use"][0] == look(tmp_path, "v.py")["use"][0] == "unsupported"


def test_classes(tmp_path: Path) -> None:
    lib = HEAD + "from .models import Item\ndef cost(x: Item) -> int:\n    ensures(lambda r: r == x.price * x.count)\n    return x.price * x.count\n"
    use = HEAD + "from shop.models import Item as Thing\nfrom shop.lib import cost\ndef use(n: int) -> int:\n    ensures(lambda r: r == n)\n    return cost(Thing(n))\n"
    box = "from dataclasses import dataclass\nfrom .models import Item\n@dataclass(frozen=True)\nclass Box:\n    item: Item\n"
    write(tmp_path, {"shop/__init__.py": "", "shop/models.py": ITEM, "shop/lib.py": lib, "shop/box.py": box})
    assert status(tmp_path, {"app.py": use}) == ("verified", "")
    assert status(tmp_path, {"app.py": HEAD + "from shop.box import Box\ndef use(b: Box) -> int:\n    ensures(lambda r: r == b.item.price)\n    return b.item.price\n"}) == ("verified", "")
    # The same name and fields, but not the same class: `==` says False in Python.
    same = HEAD + ITEM + "from shop.lib import cost\ndef use(n: int) -> int:\n    ensures(lambda r: r == n)\n    return cost(Item(n))\n"
    assert status(tmp_path, {"app.py": same})[0] == "unsupported"


def test_two_copies_of_a_class(tmp_path: Path) -> None:
    make = HEAD + "from {} import Item\ndef {}(n: int) -> Item:\n    ensures(lambda r: r.price == n and r.count == 1)\n    return Item(n)\n"
    use = HEAD + "from a import one\nfrom b import two\ndef use() -> bool:\n    ensures(lambda r: r)\n    return one(1) == two(1)\n"
    write(tmp_path, {"src/shop/__init__.py": "", "src/shop/models.py": ITEM, "a.py": make.format("shop.models", "one"), "b.py": make.format("shop.models", "two"), "app.py": use})
    assert look(tmp_path, "app.py")["use"][0] == "verified"
    write(tmp_path, {"b.py": make.format("src.shop.models", "two")})
    assert look(tmp_path, "app.py")["use"][0] == "unsupported"
    # Through a relative import.
    write(tmp_path, {"src/shop/b.py": make.format(".models", "two"), "app.py": use.replace("from b", "from src.shop.b")})
    assert look(tmp_path, "app.py")["use"][0] == "unsupported"
    # A program that is started as `app.py` and imported by another file has its classes twice.
    write(tmp_path, {"c.py": make.format("app", "two"), "app.py": HEAD + ITEM + "from c import two\ndef use() -> bool:\n    ensures(lambda r: r)\n    return Item(1) == two(1)\n"})
    assert look(tmp_path, "app.py")["use"][0] == "unsupported"


def test_errors_and_changes(tmp_path: Path) -> None:
    lib = HEAD + "def push(xs: list[int], n: int) -> None:\n    modifies(xs)\n    raises(ValueError, n < 0)\n    ensures(lambda: len(xs) > 0 and xs[-1] == n)\n    if n < 0:\n        raise ValueError\n    xs.append(n)\n"
    use = HEAD + "from lib import push\ndef use(n: int) -> int:\n    raises(ValueError, n < 0)\n    ensures(lambda r: r == n)\n    xs = [1]\n    push(xs, n)\n    return xs[-1]\n"
    assert status(tmp_path, {"app.py": use, "lib.py": lib}) == ("verified", "")
    assert status(tmp_path, {"app.py": use.replace("    raises(ValueError, n < 0)\n", ""), "lib.py": lib})[0] == "not proved"


def test_commands(tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch) -> None:
    def git(*args: str) -> None:
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=tmp_path, check=True, capture_output=True)

    monkeypatch.chdir(tmp_path)
    use = "from shop.lib import cost\nfrom shop.models import Item\n" + HEAD + "def use(x: Item) -> int:\n    ensures(lambda r: r == x.price)\n    return cost(x)\n"
    lib = "from .models import Item\n" + HEAD + "def cost(x: Item) -> int:\n    ensures(lambda r: r == x.price)\n    return x.price\n"
    write(tmp_path, {"app.py": use, "shop/__init__.py": "", "shop/lib.py": lib, "shop/models.py": ITEM})
    git("init", "-q")
    git("add", ".")
    git("commit", "-qm", "one")
    assert main(["check", "."]) == main(["check", "app.py"]) == main(["audit", "."]) == main(["diff", ".", "--base", "HEAD"]) == 0
    capsys.readouterr()
    # The old contracts are read with the old classes.
    write(tmp_path, {"shop/models.py": ITEM.replace("price", "cost"), "app.py": use.replace("price", "cost"), "shop/lib.py": lib.replace("price", "cost")})
    assert main(["diff", "app.py", "--base", "HEAD"]) == 1
    assert "a class it uses changed" in capsys.readouterr().out
    write(tmp_path, {"shop/models.py": ITEM, "app.py": use, "shop/lib.py": lib.replace("return x.price", "return 0")})
    assert main(["diff", "app.py", "--base", "HEAD"]) == main(["check", "app.py"]) == main(["audit", "app.py"]) == 1
    assert "it relies on cost in lib.py, which is not proved" in capsys.readouterr().out
    # A file that cannot be read stops itself and what uses it, and nothing else.
    write(tmp_path, {"shop/lib.py": "def (", "ok.py": ONE})
    assert main(["check", "."]) == 1
    out = capsys.readouterr().out
    assert "verified    one" in out and "unsupported use" in out and "error" in out and "lib.py cannot be read" in out


NOOP = HEAD + "def noop() -> int:\n    ensures(lambda r: r == 0)\n    return 0\n"
APP = "from shop import one\n" + USE


@pytest.mark.parametrize(
    "files",
    [
        # A folder without `__init__.py` takes the place of the function too.
        {"app.py": "from shop.one.x import noop\n" + APP, "shop/__init__.py": "from .impl import one\n", "shop/impl.py": ONE, "shop/one/x.py": NOOP},
        # A file that changes another one, and runs with this one.
        {"app.py": "from helpers import noop\nfrom lib import one\n" + USE, "lib.py": ONE, "helpers.py": "import lib\nlib.one = 3\n" + NOOP},
        {"app.py": "from mid import x\nfrom lib import one\n" + USE, "lib.py": ONE, "mid.py": "def f():\n    import helpers\n", "helpers.py": "import lib\nlib.one = 3\n"},
        {"app.py": "import helpers\nfrom lib import one\n" + USE, "lib.py": ONE, "helpers.py": "import lib as z\nsetattr(z, 'one', 3)\n"},
        {"app.py": "from shop.lib import one\n" + USE, "shop/lib.py": ONE, "shop/__init__.py": "from . import lib\nlib.one = 3\n"},
        {"app.py": "import helpers\nfrom pyproven.std.ints import sign as one\n" + USE.replace("one()", "one(4)"), "helpers.py": "from pyproven.std import ints\nints.sign = 3\n"},
        # Python can take either file.
        {"in/app.py": "from lib import one\n" + USE, "in/lib.py": ONE, "in/pyproject.toml": "", "lib.py": ONE},
        {"in/app.py": "from lib import one\n" + USE, "in/lib.py": ONE, "in/setup.py": "", "lib.py": ONE},
        {"app.py": "from shop.lib import one\n" + USE, "shop/__init__.py": "__path__.insert(0, 'x')\n", "shop/lib.py": ONE},
    ],
)
def test_what_other_files_can_change(tmp_path: Path, files: dict[str, str]) -> None:
    got = status(tmp_path, files, "in/app.py" if "in/app.py" in files else "app.py")
    assert got[0] == "unsupported" and got[1]


def test_a_file_in_the_place_of_a_function_in_its_own_package(tmp_path: Path) -> None:
    write(tmp_path, {"shop/__init__.py": "from .impl import one\n" + USE, "shop/impl.py": ONE, "shop/one.py": "", "pack/__init__.py": ONE + USE.removeprefix(HEAD), "pack/one/x.py": ""})
    write(tmp_path, {"size/__init__.py": HEAD + "def use(xs: list[int]) -> int:\n    ensures(lambda r: r >= 0)\n    return len(xs)\n", "size/len.py": ""})
    assert [look(tmp_path, f"{x}/__init__.py")["use"][0] for x in ("shop", "pack", "size")] == ["unsupported"] * 3


def test_a_file_that_changes_what_imports_it(tmp_path: Path) -> None:
    write(tmp_path, {"app.py": "import helpers\n" + ONE + USE.removeprefix(HEAD), "helpers.py": "import app\napp.one = 3\n"})
    assert look(tmp_path, "app.py")["use"][0] == "unsupported"


def test_a_link_to_a_file(tmp_path: Path) -> None:
    write(tmp_path, {"real/app.py": "from lib import one\n" + USE, "real/lib.py": ONE, "in/lib.py": ONE})
    (tmp_path / "in/app.py").symlink_to(tmp_path / "real/app.py")
    assert look(tmp_path, "in/app.py")["use"][0] == "unsupported" and look(tmp_path, "real/app.py")["use"][0] == "verified"


def test_ordinary_packages(tmp_path: Path) -> None:
    # The file is imported first, so the function stays in its place. A test that changes things does not run with the rest.
    write(tmp_path, {"shop/__init__.py": "from .one import one\nfrom .data import x\n", "shop/one.py": ONE, "shop/data/x.txt": "", "shop/deep/pyproject.toml": "", "tests/test_it.py": "import shop.one\nshop.one.one = 3\n"})
    assert status(tmp_path, {"app.py": "import json, os.path\n" + APP})[0] == "verified"


@pytest.mark.parametrize(
    "helper",
    [
        "import lib\nm = lib\nm.one = 3\n",
        "import lib\nlib.__dict__['one'] = 3\n",
        "import lib\nlib.__dict__.update(one=3)\n",
        "import lib\nvars(lib)['one'] = 3\n",
        "import lib\nlib.len = 3\n",
        "import lib\nname = 'one'\nsetattr(lib, name, 3)\n",
        "import importlib\nimportlib.import_module('lib').one = 3\n",
        "import shop.deep\nshop.deep.lib.one = 3\n",
        "exec('import lib')\n",
        "import builtins\nbuiltins.len = 3\n",
        "import sys\nsys.modules['app'].one = 3\n",
        "import sys\nsys.modules['lib'] = 3\n",
        "import __main__\n__main__.one = 3\n",
        "from lib import Item\nItem.__eq__ = 3\n",
        "from lib import Item as It\nIt.price = 3\n",
        "from lib import one\none.__code__ = 3\n",
        "import shop\nshop.__path__.insert(0, 'x')\n",
        "from sys import modules\nmodules['lib'].one = 3\n",
        "import sys as s\ns.modules['lib'].one = 3\n",
        "__builtins__['len'] = 3\n",
        "import lib\ngetattr(lib, 'x', lib)\nm = getattr(lib, 'one')\nm.__code__ = 3\n",
        "import lib\na, b = lib, 3\na.one = 3\n",
        "import lib\nfor m in (lib,):\n    m.one = 3\n",
        "import lib\nlib.requires = 3\n",
        "from api import impl\nimpl.one = 3\n",
        "import api\napi.again.one = 3\n",
        "import shop, api\napi.add(shop.__path__)\n",
        "import lib\nlib.one.__kwdefaults__['k'] = 2\n",
        "from lib import one\none.__kwdefaults__.update(k=2)\n",
        "import lib\nd = lib.one.__kwdefaults__\nd['k'] = 2\n",
    ],
)
def test_files_that_change_others(tmp_path: Path, helper: str) -> None:
    write(tmp_path, {"lib.py": ONE + ITEM, "shop/deep/__init__.py": "import lib\n", "helpers.py": helper, "api.py": "import lib\nimpl = lib\nagain = impl\n"})
    own = ONE + USE.removeprefix(HEAD)
    assert status(tmp_path, {"app.py": "import importlib\nimportlib.import_module('helpers')\nfrom lib import one\n" + USE})[0] == "unsupported"
    # What it changes may be shared by all files, and then this matters for a file that imports nothing else.
    assert status(tmp_path, {"app.py": "import helpers\n" + own})[0] == ("unsupported" if any(x in helper for x in ("builtins", "sys.", "__main__", "exec", "__path__", "import_module", "shop.deep", "modules")) else "verified")


@pytest.mark.parametrize(
    "helper",
    [
        "import sys\nif 'pytest' in sys.modules:\n    x = sys.modules[__name__]\n",
        "import builtins\nbuiltins.print('')\n",
        "def wraps(f):\n    def w():\n        return f()\n    w.__name__ = f.__name__\n    w.__wrapped__ = f\n    return w\n",
        "class D(dict):\n    def __init__(self):\n        self.__dict__ = self\n",
        "import config\nconfig.DEBUG = True\nconfig.names['x'] = 1\nconfig.settings.debug = True\n",
        "import shop.config as c\nc.DEBUG = True\n",
        "from config import settings, S\nsettings.debug = True\nS.debug = True\nsetattr(settings, 'x', 1)\n",
        "import sys\nfor k in ('x', 'y'):\n    setattr(sys.modules[__name__], k, 1)\n",
        "import shop.config\nshop.config.DEBUG = True\nshop.config.READY = True\n",
        "class T:\n    pass\nT.__test__ = False\nT.__repr__ = lambda self: ''\ndef f():\n    pass\nf.__annotations__ = {}\nf.__text_signature__ = None\n",
        "class Retry:\n    pass\nRetry.DEFAULT = Retry()\nRetry.count = 1\nRetry.count += 1\n",
        "import shop, pkgutil\nfor x in pkgutil.iter_modules(shop.__path__):\n    pass\n",
    ],
)
def test_ordinary_code_is_not_refused(tmp_path: Path, helper: str) -> None:
    config = "class S:\n    debug = False\nsettings = S()\nDEBUG = False\nnames = {}\n"
    write(tmp_path, {"lib.py": ONE, "config.py": config, "shop/config.py": config, "shop/__init__.py": "# not __path__\n", "helpers.py": helper})
    assert status(tmp_path, {"app.py": "import helpers\nfrom lib import one\n" + USE})[0] == "verified"
    assert status(tmp_path, {"app.py": helper + "from lib import one\n" + USE})[0] == ("unsupported" if "sys.modules" in helper or "builtins" in helper else "verified")


def test_packages_in_packages(tmp_path: Path) -> None:
    write(tmp_path, {"shop/__init__.py": "from .one.core import one\n", "shop/one/__init__.py": "", "shop/one/core.py": ONE})
    assert status(tmp_path, {"app.py": APP})[0] == "verified"
    # Left over from a folder that is gone.
    write(tmp_path, {"old/__init__.py": ONE, "old/one/__pycache__/core.pyc": ""})
    assert status(tmp_path, {"app.py": APP.replace("shop", "old")})[0] == "verified"
    # This `one` is not the file in the package, as far as Python is concerned.
    write(tmp_path, {"pack/__init__.py": "from one import one\n", "pack/one.py": ONE})
    assert status(tmp_path, {"app.py": APP.replace("shop", "pack")})[0] == "unsupported"
    # A folder without Python files still runs the package it is in.
    write(tmp_path, {"lib.py": ONE, "bad/__init__.py": "import lib\nlib.one = 3\n", "bad/data/x.txt": ""})
    assert status(tmp_path, {"app.py": "import bad.data\nfrom lib import one\n" + USE})[0] == "unsupported"


def test_the_order_of_files_makes_no_difference(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    helper = "import shop.lib\nshop.lib.one = 3\n" + NOOP
    write(tmp_path, {"shop/__init__.py": "", "shop/lib.py": ONE, "shop/other.py": NOOP, "helpers.py": helper, "a.py": "import shop.lib\n"})
    write(tmp_path, {"app.py": "from shop.other import noop\nfrom helpers import noop as n\nfrom shop.lib import one\n" + USE})
    assert look(tmp_path, "app.py")["use"][0] == "unsupported"
    for names in (["a.py", "app.py"], ["app.py", "a.py"], ["shop", "app.py"], ["."]):
        assert main(["check", *[str(tmp_path / n) for n in names]]) == 1
    # A variable of a package with the name of a file in it.
    write(tmp_path, {"shop/__init__.py": "lib = None\n"})
    assert look(tmp_path, "app.py")["use"][0] == "unsupported"


def test_packages_that_say_where_their_files_are(tmp_path: Path) -> None:
    for text, fine in {"from .hook import add\nadd(__path__)\n": False, "p = __path__\n": False, "__path__ += ['x']\n": False, "import pkgutil\nx = list(pkgutil.iter_modules(__path__))\ny = __path__[0]\n": True}.items():
        write(tmp_path, {"shop/__init__.py": text, "shop/lib.py": ONE, "shop/hook.py": ""})
        assert status(tmp_path, {"app.py": "from shop.lib import one\n" + USE})[0] == ("verified" if fine else "unsupported"), text


def test_many_names_for_things_do_not_take_forever(tmp_path: Path) -> None:
    many = "import lib\n" + "".join(f"def f{i}(a, b):\n    a = a.copy() if a else b\n    b = b.next if a else a\n    a.seen = b.get(a, b)\n    a['k'] = 1\n" for i in range(300))
    chain = "import lib\nx0 = lib\n" + "".join(f"x{i + 1} = x{i}\n" for i in range(300))
    write(tmp_path, {"lib.py": ONE, "helpers.py": many, "links.py": chain})
    assert status(tmp_path, {"app.py": "import helpers, links\nfrom lib import one\n" + USE})[0] == "verified"
    write(tmp_path, {"links.py": chain + "x300.one = 3\n"})
    assert look(tmp_path, "app.py")["use"][0] == "unsupported"


@pytest.mark.parametrize("helper", [
    "import shop.api\nx = shop.api.sub.lib\nx.one = 3\n",
    "import shop.api\nt = shop.api.shop.sub\nt.lib.one = 3\n",
    "from shop.last import again\nagain.one = 3\n",
    "import shop.api\nm = shop.api.sub.lib\nsetattr(m, 'one', 3)\n",
])  # fmt: skip
def test_a_file_reached_through_others(tmp_path: Path, helper: str) -> None:
    write(tmp_path, {"shop/__init__.py": "", "shop/lib.py": ONE, "shop/api.py": "import shop\nfrom shop import sub\n", "shop/sub.py": "from shop import lib\n"})
    write(tmp_path, {"shop/last.py": "import shop.api\nagain = shop.api.sub.lib\n", "helpers.py": helper, "app.py": "from helpers import noop\nfrom shop.lib import one\n" + USE})
    assert look(tmp_path, "app.py")["use"][0] == "unsupported"
    for names in (["shop", "app.py"], ["app.py", "shop"], ["helpers.py", "app.py"], ["."]):
        assert main(["check", *[str(tmp_path / n) for n in names]]) == 1
