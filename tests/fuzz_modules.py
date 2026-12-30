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
            kinds = [f"import {other}\n{other}.{r.choice(NAMES)} = lambda: 0", f"{r.choice(NAMES)} = {r.choice(NAMES)}", f"class {r.choice(NAMES)}:\n    f = staticmethod(lambda: 0)", f"from {other} import *"]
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
    a = p.parse_args()
    seen: Counter[str] = Counter()
    problems, start = 0, time.time()
    for i in range(a.count):
        if time.time() - start > a.seconds:
            break
        w = Writer(random.Random(f"{a.seed} {i}"))
        lines, call = w.app()
        text = f"{lines}\n{HEAD}def use() -> int:\n    ensures(lambda r: r == WANT)\n    return {call}()\n"
        with tempfile.TemporaryDirectory() as folder:
            top = Path(folder).resolve()
            for name, x in {**w.files, "pyproject.toml": "", "app.py": text}.items():
                (top / name).parent.mkdir(parents=True, exist_ok=True)
                (top / name).write_text(x)
            found = [k for k in range(w.value + 1) if (s := next((r for r in check(text.replace("WANT", str(k)), 2000, path=top / "app.py") if r.name == "use"), None)) and s.status == "verified"] if usable(text, top) else []
            seen["proved" if found else "refused"] += 1
            if not found:
                continue
            seen["through a file" if "." in call else "by name"] += 1
            r = subprocess.run([sys.executable, "-c", RUN, folder], capture_output=True, text=True)
        if r.returncode:
            why = r.stderr.strip().splitlines()[-1]
            # The program does not start at all.
            broken = "in <module>\n" in r.stderr and ", in use" not in r.stderr
            seen["does not start" if broken else "fails"] += 1
            if broken:
                continue
        else:
            why = r.stdout.strip()
        if why != str(found[0]) or len(found) > 1:
            problems += 1
            print(f"PROBLEM seed {a.seed} case {i}: proved {found}, Python: {why}")
            for name, x in {**w.files, "app.py": text}.items():
                print(f"--- {name}\n{x}")
    print(f"seed {a.seed}: {problems} problem(s). {dict(seen)}")
    sys.exit(bool(problems))


def usable(text: str, top: Path) -> bool:
    """Whether the call is understood at all, which saves trying every number."""
    return any(r.name == "use" and r.status != "unsupported" for r in check(text.replace("WANT", "0"), 2000, path=top / "app.py"))


if __name__ == "__main__":
    main()
