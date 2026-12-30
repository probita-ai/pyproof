"""Tries every way to look at something with every way to change it, in one expression or a few lines, against real Python.

    python tests/all_pairs.py --part 1/4

Unlike the other testers, nothing here is left to chance. For each program, it is claimed that what really happens does not
happen. That must never be proved.
"""

from __future__ import annotations

import argparse
import copy
import itertools
from collections import Counter
from typing import Any

import fuzz_classes
import fuzz_values as base
from pyproven.verify import Run, check

START = fuzz_classes.START + '''def size(g: list[list[int]]) -> int:
    ensures(lambda r: r == (len(g[0]) if len(g) > 0 else -1))
    return len(g[0]) if g else -1


def number(h: list[Q]) -> int:
    ensures(lambda r: r == (h[0].n * 10 + len(h[0].xs) if len(h) > 0 else -1))
    return h[0].n * 10 + len(h[0].xs) if h else -1


def shrink(g: list[list[int]]) -> int:
    modifies(g)
    requires(len(g) > 0 and len(g[0]) > 0)
    ensures(lambda r: r == 0 and len(g) == len(old(g)) and len(g[0]) == len(old(g)[0]) - 1 and all(i == 0 or g[i] == old(g)[i] for i in range(len(g))))
    g[0].pop()
    return 0


def fresh_row(g: list[list[int]]) -> int:
    modifies(g)
    requires(len(g) > 0)
    ensures(lambda r: r == 0 and len(g) == len(old(g)) and all(len(row) == 0 for row in g))
    for i in range(len(g)):
        invariant(len(g) == len(old(g)) and all(len(g[j]) == 0 for j in range(i)))
        g[i] = []
    return 0


'''
INPUTS: dict[str, Any] = {"g": [[1], [2, 3]], "h": [base.Q(1, [4]), base.Q(2, [5, 6])], "a": base.Q(3, [7])}
# What is looked at, and how it is turned into a number together with a change `{c}`.
ROWS = ["g", "list(g)", "g.copy()", "g[0:]", "(g + g)", "g[:1]"]
ROW = ["g[0]", "g[-1]", "list(g)[0]", "g[0:][0]", "(g + g)[0]", "list(g[0])", "g[0][0:]", "h[0].xs", "list(h)[0].xs", "h[0:][0].xs", "a.xs", "list(a.xs)"]
OBJECT = ["h[0]", "h[-1]", "a", "list(h)[0]", "h[0:][0]"]
WHOLE = ["h", "list(h)", "h[0:]", "h.copy()"]
CHANGE = ["a.again()", "h[0].again()", "g[0].pop()", "g[-1].pop()", "len(g.pop())", "shrink(g)", "fresh_row(g)", "h[0].xs.pop()", "h[0].add(1)", "h[0].both(h[0].add(1))", "h.pop().n", "reach(h, 0)", "a.add(1)", "a.xs.pop()", "h[0].beside(h)", "push(a.xs, 1)", "a.logged(1)[0]", "h[0].logged(1)[0]", "a.beside(h)"]
USE = {
    "rows": ["size({x}, ) + {c} * 0", "len({x}[{c} * 0])", "(1 if {x} == [[{c}]] else 0)", "(1 if [[{c}], [2, 3]] == {x} else 0)", "len(({x} + [[{c}]])[0])", "{x}[{c} * 0][0]", "both_of({x}[0], {c})"],
    "row": ["len({x}) + {c}", "{c} + len({x})", "both_of({x}, {c})", "len({x} + [{c}])", "{x}[0] + {c}", "{x}[{c} * 0]", "(1 if {x} == [{c}] else 0)", "(1 if {c} in {x} else 0)", "len({x} if {c} > 90 else [1])"],
    "object": ["{x}.n + {c}", "{x}.both({c})", "{x}.add({c})", "both_of({x}.xs, {c})", "(1 if {x} == Q({c}, [4]) else 0)", "(1 if {x}.xs == {x}.logged({c}) else 0)", "trades({x}, {c})"],
    "whole": ["number({x}) + {c}", "{x}[{c} * 0].n", "{x}[{c} * 0].both(1)", "h[0].beside({x}) + {c}", "both_of({x}[0].xs, {c})", "numbers({x}, {c})"],
}
# The same over a few lines.
LINES = {
    "rows": ["w = {x}\n    n = {c}\n    n = n + size(w)", "w = {x}\n    w[0].append(9)\n    n = {c}", "n = 0\n    for w in {x}:\n        n = {c}\n        n = len(w)", "g[{c} * 0] = [9]\n    n = size({x})", "g[{c} * 0].append(9)\n    n = size({x})", "g[{c} * 0] += [9, 9]\n    n = 0"],
    "row": ["w = {x}\n    n = {c}\n    n = n + len(w)", "w = {x}\n    w.append(9)\n    n = {c}", "n = 0\n    for i, w in enumerate({x}):\n        n = {c}\n        n = i", "g[0] = {x}\n    n = {c}", "a.xs = {x}\n    n = {c}", "g.append({x})\n    n = {c}", "{x}[{c} * 0] = 9\n    n = 0", "{x}.append({c})\n    n = 0", "{x} += [{c}]\n    n = 0", "g[0][{c} * 0] = len({x})\n    n = 0", "n, m = len({x}), {c}\n    n = n + m", "n = 0\n    g[0], n = {x}, {c}"],
    "object": ["w = {x}\n    n = {c}\n    n = n + w.n", "w = {x}\n    w.n = 9\n    n = {c}", "h.append({x})\n    n = {c}", "h[0] = {x}\n    n = {c}", "{x}.n = {c}\n    n = 0", "{x}.n += {c}\n    n = 0", "{x}.n, n = {c}, {x}.n", "w = Q({c}, {x}.xs)\n    n = len(w.xs)\n    w.xs.append(1)", "{x}.note({c})\n    n = {x}.n"],
    "whole": ["w = {x}\n    n = {c}\n    n = n + number(w)", "w = {x}\n    w[0].n = 9\n    n = {c}", "n = 0\n    for q in {x}:\n        n = {c}\n        n = q.n", "h[{c} * 0].n = 9\n    n = number({x})", "h[{c} * 0].note(9)\n    n = number({x})", "h[{c} * 0].xs.append(9)\n    n = 0", "n = 0\n    try:\n        n = {x}[0].grab() + {c}\n    except ValueError:\n        n = number({x})", "try:\n        n = {c}\n        n = {x}[-1].grab()\n    except ValueError:\n        n = 7\n    finally:\n        h[0].n += 1"],
}
MORE = '''def numbers(h: list[Q], n: int) -> int:
    ensures(lambda r: r == (h[0].n if len(h) > 0 else -1) * 10 + n)
    return (h[0].n if h else -1) * 10 + n


def trades(q: Q, n: int) -> int:
    ensures(lambda r: r == q.n * 10 + len(q.xs) + n)
    return q.n * 10 + len(q.xs) + n


'''


def programs() -> list[str]:
    kinds = {"rows": ROWS, "row": ROW, "object": OBJECT, "whole": WHOLE}
    out = []
    for kind, looks in kinds.items():
        for x, c in itertools.product(looks, CHANGE):
            out += ["n = " + u.replace("({x}, )", "({x})").replace("{x}", x).replace("{c}", c) for u in USE[kind]]
            out += [u.replace("{x}", x).replace("{c}", c) for u in LINES[kind]]
    return [body for body in dict.fromkeys(out) if valid(body)]


def valid(body: str) -> bool:
    """Some ways to look at a thing cannot be assigned to: `list(g[0]) += [1]` is not Python."""
    try:
        compile(f"def f():\n    {body}\n", "body", "exec")
    except SyntaxError:
        return False
    return True


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--part", default="1/1", help="such as 2/4")
    args = parser.parse_args()
    k, of = map(int, args.part.split("/"))
    Run.trivial = lambda self, st: None  # type: ignore[method-assign]
    tally: Counter[str] = Counter()
    problems = 0
    head = START + MORE + "def f(g: list[list[int]], h: list[Q], a: Q) -> int:\n" + "".join(f"    requires({base.same(n, v)})\n" for n, v in INPUTS.items()) + "    modifies(g, h, a)\nPROMISE\n"
    for body in programs()[k - 1 :: of]:
        source = f"{head}    {body}\n    return n\n"
        failed: Exception | None = None
        try:
            out, after = base.run(tupled(source.replace("PROMISE", "")), copy.deepcopy(INPUTS))
            claim = "not (" + " and ".join([base.same("r", out[0]), *[base.same(n, after[n]) for n in INPUTS]]) + ")"
        except base.Skip:
            continue
        except (IndexError, ValueError, TypeError, AttributeError, UnboundLocalError, base.Broken) as e:
            failed, claim = e, "r != r"
        try:
            [r] = check(source.replace("PROMISE", f"    ensures(lambda r: {claim})"), 1000, {"f"})
        except Exception as e:  # noqa: BLE001
            problems += 1
            print(f"\nCRASH {e!r}\n    {body}")
            continue
        tally[r.status] += 1
        if r.status == "verified":
            problems += 1
            print(f"\nFALSE PROOF {failed or claim}\n    {body}")
    print(f"part {args.part}: {problems} problem(s). {dict(tally)}")
    return 1 if problems else 0


def tupled(source: str) -> str:
    """The last `return n` as a tuple, which is what `run` takes."""
    return "return (n,)".join(source.rsplit("return n", 1))


if __name__ == "__main__":
    raise SystemExit(main())
