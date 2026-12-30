"""Writes small projects at random, with files, packages and names that get in each other's way.

Whatever pyproven proves about `use()` must be what Python gives for it.

    python tests/fuzz_modules.py --count 200 --seed 1
"""

from __future__ import annotations

import argparse
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

from pyproven.verify import check

HEAD = "from pyproven import ensures\n"
NAMES = ["a", "b", "f"]
RUN = "import sys, runpy; sys.path.insert(0, sys.argv[1]); print(runpy.run_path(sys.argv[1] + '/app.py')['use']())"


CLASS = "from dataclasses import dataclass\n@dataclass(frozen=True)\nclass Item:\n    n: int\n"


def classes(r: random.Random) -> tuple[dict[str, str], str]:
    """Files that hand each other a class, and one that compares what comes out of them."""
    paths = r.sample(["a.py", "b.py", "p/a.py", "p/b.py", "p/c.py", "p/__init__.py", "p/q/a.py"], r.randint(2, 5))
    full = {p: p.removesuffix(".py").removesuffix("/__init__").replace("/", ".") for p in paths} | {"app.py": "app"}

    def way(path: str) -> str:
        """A name for something in another file, with the import that gives it."""
        # Mostly from those further on, since files that import each other often do not start.
        after = [p for p in paths if path == "app.py" or paths.index(p) > paths.index(path)]
        other = r.choice(after if after and r.random() < 0.8 else [p for p in full if p != path])
        name = full[other]
        last = name.split(".")[-1]
        if "/" in path and r.random() < 0.2 and "/" in other:
            # As if this file was started in its own folder.
            name = last
        folder = name.rpartition(".")[0]
        if other in owners and r.random() < 0.5:
            return f"from {name} import Item as I{len(name)}, make as m{len(name)}\n@{len(name)}"
        kinds = [(f"import {name}", name), (f"import {name} as z{len(name)}", f"z{len(name)}"), (f"import {name} as v{len(name)}", f"v{len(name)}")]
        if folder:
            kinds += [(f"from {folder} import {last} as y{len(name)}", f"y{len(name)}")]
        line, start = r.choice(kinds)
        return f"{line}\n@{start + '.' if start else ''}{'' if start else len(name)}"

    files: dict[str, str] = {}
    owners: set[str] = set()
    for path in [*reversed(paths), "app.py"]:
        line, _, start = way(path).partition("\n@")
        item = start + "Item" if start.endswith(".") else f"I{start}"
        own = r.random() < (0.3 if path != paths[-1] else 0.95)
        kept = CLASS if own else ""
        at = "Item" if own else item
        # Where the class can be had by name.
        if own:
            owners.add(path)
        parts = [line, kept] if not own or r.random() < 0.3 else [kept, line]
        text = "\n".join([HEAD, *parts, f"def make() -> {at}:\n    ensures(lambda r: r == {at}(1))\n    return {at}(1)", ""])
        if path == "app.py":
            again, _, start = way(path).partition("\n@")
            other = start + "make" if start.endswith(".") else f"m{start}"
            text += f"{again}\ndef use() -> bool:\n    ensures(lambda r: r == WANT)\n    return {r.choice(['make()', at + '(1)'])} {r.choice(['==', '!='])} {other}()\n"
        files[path] = text
    return files, files.pop("app.py")


class Writer:
    def __init__(self, r: random.Random) -> None:
        self.r, self.value = r, 0
        self.files: dict[str, str] = {}
        folders = [""]
        for _ in range(r.randint(1, 3)):
            folder = r.choice(folders) + r.choice(["p", "q", "a", "b"]) + "/"
            if folder not in folders:
                folders.append(folder)
        self.paths = [f + "__init__.py" for f in folders[1:] if r.random() < 0.8]
        for f in folders:
            self.paths += [f"{f}{n}.py" for n in ("a", "b", "f", "c") if r.random() < (0.5 if f else 0.3)]
        self.names = [p.removesuffix("/__init__.py").removesuffix(".py").replace("/", ".") for p in self.paths]
        for p in self.paths:
            self.files[p] = self.text(p, r.choice([0, 1, 1, 2]))

    def line(self, path: str) -> str:
        r = self.r
        whole = r.choice(self.names or ["a"])
        folder, _, last = whole.rpartition(".")
        alias = f" as {r.choice(NAMES)}" if r.random() < 0.3 else ""
        kinds = [f"import {whole}{alias}"] * 4 + [f"from {whole} import {r.choice(NAMES)}{alias}"] * 3
        kinds += [f"from {folder} import {last}{alias}"] * 3 if folder else []
        if "/" in path:
            dots = "." * r.choice([1, 1, 1, 2]) if path.count("/") > 1 else "."
            kinds += [f"from {dots} import {r.choice(NAMES)}{alias}"] * 3 + [f"from {dots}{r.choice(NAMES)} import {r.choice(NAMES)}{alias}"] * 2
        if r.random() < 0.12:
            other = r.choice(self.names or ["a"])
            kinds = [f"import {other}\n{other}.{r.choice(NAMES)} = lambda: 0", f"{r.choice(NAMES)} = {r.choice(NAMES)}", f"class {r.choice(NAMES)}:\n    f = staticmethod(lambda: 0)", f"from {other} import *", "class F:\n    a = b = f = staticmethod(lambda: 0)\ndef __getattr__(n):\n    if n[0] == '_':\n        raise AttributeError(n)\n    return F"]
        return r.choice(kinds)

    def text(self, path: str, lines: int) -> str:
        out = [self.line(path) for _ in range(lines)]
        for n in NAMES:
            if self.r.random() < (0.25 if path.endswith("__init__.py") else 0.5):
                self.value += 1
                out.append(f"def {n}() -> int:\n    ensures(lambda r: r == {self.value})\n    return {self.value}")
        self.r.shuffle(out)
        return HEAD + "\n".join(out) + "\n"

    def app(self) -> tuple[str, str]:
        lines = [self.line("app.py") for _ in range(self.r.randint(1, 3))]
        starts = [x for s in lines for x in s.split("\n")[:1] if "import " in x and "*" not in x]
        if not starts:
            return "\n".join(lines), "a.f"
        s = self.r.choice(starts)
        name = s.split(" as ")[1] if " as " in s else s.split("import ")[1]
        if s.startswith("import") and self.r.random() < 0.3:
            name = name.split(".")[0]
        return "\n".join(lines), ".".join([name, *self.r.choices(NAMES, k=self.r.choice([1, 1, 1, 2, 0]))])


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--count", type=int, default=100)
    p.add_argument("--seed", type=int, default=random.randrange(10**6))
    p.add_argument("--seconds", type=float, default=1e9)
    p.add_argument("--classes", action="store_true", help="compare classes instead of calling functions")
    a = p.parse_args()
    seen: Counter[str] = Counter()
    problems, start = 0, time.time()
    for i in range(a.count):
        if time.time() - start > a.seconds:
            break
        r = random.Random(f"{a.seed} {i}")
        if a.classes:
            files, text = classes(r)
            wants, call = ["False", "True"], ""
        else:
            w = Writer(r)
            lines, call = w.app()
            text = f"{lines}\n{HEAD}def use() -> int:\n    ensures(lambda r: r == WANT)\n    return {call}()\n"
            files, wants = w.files, [str(k) for k in range(w.value + 1)]
        with tempfile.TemporaryDirectory() as folder:
            top = Path(folder).resolve()
            for name, x in {**files, "pyproject.toml": "", "app.py": text}.items():
                (top / name).parent.mkdir(parents=True, exist_ok=True)
                (top / name).write_text(x)
            found = [k for k in wants if (s := next((r for r in check(text.replace("WANT", k), 2000, path=top / "app.py") if r.name == "use"), None)) and s.status == "verified"] if usable(text.replace("WANT", wants[0]), top) else []
            seen["proved" if found else "refused"] += 1
            if not found:
                continue
            seen["through a file" if "." in call else "by name"] += 1
            ran = subprocess.run([sys.executable, "-c", RUN, folder], capture_output=True, text=True)
        if ran.returncode:
            why = ran.stderr.strip().splitlines()[-1]
            # The program does not start at all.
            broken = "in <module>\n" in ran.stderr and ", in use" not in ran.stderr
            seen["does not start" if broken else "fails"] += 1
            if broken:
                continue
        else:
            why = ran.stdout.strip()
        if why != found[0] or len(found) > 1:
            problems += 1
            print(f"PROBLEM seed {a.seed} case {i}: proved {found}, Python: {why}")
            for name, x in {**files, "app.py": text}.items():
                print(f"--- {name}\n{x}")
    print(f"seed {a.seed}: {problems} problem(s). {dict(seen)}")
    sys.exit(bool(problems))


def usable(text: str, top: Path) -> bool:
    """Whether the call is understood at all, which saves trying every number."""
    return any(r.name == "use" and r.status != "unsupported" for r in check(text, 2000, path=top / "app.py"))


if __name__ == "__main__":
    main()
