"""Writes random functions that change objects and lists inside each other, and compares proofs with real runs.

    python tests/fuzz_classes.py --seed 1 --seconds 40

Like fuzz_values.py, but small, so that many more are tried: most mistakes here would be about which names see a change.
"""

from __future__ import annotations

import argparse
import random
import time
from collections import Counter
from typing import Any

import fuzz_values as base
from pyproven.verify import Run, check

START = base.HEAD[: base.HEAD.index("@dataclass(frozen=True)")] + base.HEAD[base.HEAD.index("@dataclass\nclass Q") : base.HEAD.index("def first(")] + base.HEAD[base.HEAD.index("def push(") : base.HEAD.index("def copied(")]
START += '''def itself(xs: list[int]) -> list[int]:
    ensures(lambda r: r == xs)
    return xs


def same_one(q: Q) -> Q:
    ensures(lambda r: r == q)
    return q


def grown(q: Q) -> Q:
    ensures(lambda r: r.n == q.n and len(r.xs) == len(q.xs) + 1)
    return Q(q.n, q.xs + [0])


def first_size(g: list[list[int]], n: int) -> int:
    ensures(lambda r: r == (len(g[0]) if len(g) > 0 else -1))
    return len(g[0]) if g else -1


def both_of(xs: list[int], n: int) -> int:
    ensures(lambda r: r == len(xs) * 10 + n)
    return len(xs) * 10 + n


def reach(h: list[Q], k: int) -> int:
    requires(len(h) > 0)
    modifies(h)
    ensures(lambda r: r == k and len(h) == len(old(h)) and h[0].n == k and h[0].xs == old(h)[0].xs and all(i == 0 or h[i] == old(h)[i] for i in range(len(h))))
    h[0].n = k
    return k


'''
TYPES = {"n": "int", "xs": "list[int]", "a": "Q", "b": "Q", "h": "list[Q]", "g": "list[list[int]]"}


class Writer:
    def __init__(self, r: random.Random) -> None:
        self.r = r
        self.params = {k: t for k, t in TYPES.items() if k in ("n", "a") or r.random() < 0.55}
        self.objects = [x for x in ("a", "b") if x in self.params] + (["h[0]", "h[-1]"] if "h" in self.params else [])
        self.made = 0
        # Some have lists inside lists that no one else has, and copies of those.
        self.local = [x for x in ("kg", "kh") if r.random() < 0.4]
        # Working out the place can do something as well.
        self.objects += [f"h[{x} * 0]" for x in ("ys.pop()", "a.add(1)", "len(ys)")] if "h" in self.params and r.random() < 0.3 else []
        self.objects += ["kh[0]", "kh[-1]"] if "kh" in self.local else []

    def lists(self) -> list[str]:
        out = [f"{q}.xs" for q in self.objects] + (["xs"] if "xs" in self.params else []) + (["g[0]", "g[-1]"] if "g" in self.params else []) + (["kg[0]", "kg[-1]"] if "kg" in self.local else [])
        return out

    def number(self) -> str:
        r, q, xs = self.r, self.r.choice(self.objects), self.r.choice(self.lists())
        return r.choice([str(r.randint(-1, 3)), "n", f"{q}.n", f"len({xs})", f"{xs}[0]", f"{xs}[-1]", f"{q}.add({r.randint(0, 2)})", f"{q}.both(1)", f"{xs}.pop()", f"push({xs}, n)", *([f"reach(h, {r.randint(0, 3)})"] if "h" in self.params else [])])

    def list_of(self) -> str:
        r, xs = self.r, self.r.choice(self.lists())
        if r.random() < 0.6:
            return r.choice([f"list({xs})", "[1, 2]", f"{xs} + [n]", f"{xs}[0:]"])
        return r.choice([f"list({xs})", xs, f"{xs}[0:]", "[1, 2]", f"itself({xs})", f"{xs} + [n]", f"[y + n for y in {xs}]", f"grown({r.choice(self.objects)}).xs", f"same_one({r.choice(self.objects)}).xs", f"({xs} if n > 0 else {r.choice(self.lists())})"])

    def object(self) -> str:
        r, q = self.r, self.r.choice(self.objects)
        if r.random() < 0.6:
            return r.choice([f"Q({q}.n, list({q}.xs))", f"grown({q})", f"Q({self.number()}, [n])"])
        return r.choice([q, f"Q({q}.n, list({q}.xs))", f"Q({self.number()}, {self.list_of()})", f"same_one({q})", f"grown({q})", *(["h.pop()", "h[0:][0]", "list(h)[-1]"] if "h" in self.params else [])])

    def change(self) -> str:
        r, q, xs = self.r, self.r.choice(self.objects), self.r.choice(self.lists())
        more = [f"h.append({self.object()})", "h.pop()", f"h[0] = {self.object()}", f"h = {r.choice(['h[0:]', 'list(h)', 'h + h', '[a]'])}", "h[0], h[-1] = h[-1], h[0]"] if "h" in self.params else []
        more += [f"g.append({self.list_of()})", f"g[0] = {self.list_of()}", "g.pop()", f"g = {r.choice(['g[0:]', 'list(g)', 'g + g'])}"] if "g" in self.params else []
        for x in self.local:
            other = self.r.choice(["list({})", "{}[0:]", "{}.copy()", "{} + {}"]).format(x, x)
            more += [f"{x} = {other}", f"k2 = {other}", f"k2 = {other}", f"k2[0]{'.n = 9' if x == 'kh' else '.append(9)'}", f"{x}.append({self.object() if x == 'kh' else self.list_of()})"]
        return r.choice([
            f"{q}.n = {self.number()}", f"{q}.n += {self.number()}", f"{q}.xs = {self.list_of()}", f"{xs}.append({self.number()})", f"{xs}[0] = {self.number()}", f"{xs}[-1] += {self.number()}", f"{xs} += {self.list_of()}",
            f"{q}.note({self.number()})", f"n = {q}.grab()", f"n = {self.number()} + {self.number()}", f"n = {q}.both({self.number()})", f"trade({q}, {r.choice(self.objects)})", f"{q}.n, {q}.xs = {self.number()}, {self.list_of()}",
            f"{r.choice(['a', 'c', 'c'])} = {self.object()}", f"{r.choice(['xs', 'ys', 'ys'])} = {self.list_of()}", "c.n += 1", "ys.append(5)", "c.xs.append(4)", *more, *more[:2],
        ])

    def counted(self, pad: str) -> list[str]:
        """A loop that counts its rounds, so that it matters if what it goes through changes."""
        r = self.r
        self.made += 1
        source = r.choice([*self.lists(), self.list_of(), *([f"h[0:][{r.choice(['0', '-1'])}].xs", "h", "h[0:]"] if "h" in self.params else []), *(["g[0:][0]", "list(g)[-1]", "g", "g[0:]"] if "g" in self.params else [])])
        # What the source is a part of, if that can be said.
        inside = {"g[0:][0]": "g[0]", "list(g)[-1]": "g[-1]", "h[0:][0].xs": "h[0].xs", "h[0:][-1].xs": "h[-1].xs"}.get(source, source)
        i, xs = f"i{self.made}", inside if r.random() < 0.6 else r.choice(self.lists())
        change = r.choice([f"{xs}.append({r.choice(['1', '[1]', 'n'])})", f"{xs}.pop()", self.change(), "a.n += 1", f"{r.choice(self.objects)}.note(1)"])
        return [f"{pad}n = 0", f"{pad}for {i}, w in enumerate({source}):", f"{pad}    invariant(n == {i})", *[f"{pad}    invariant(len({x}) == len(old({x})))" for x in ("g", "h") if x in self.params and r.random() < 0.8], f"{pad}    if n < 4 and len({xs if '(' not in xs else 'ys'}) < 5:", f"{pad}        {change}", f"{pad}    n = {i} + 1"]

    def statement_with_uses(self) -> str:
        """Looks at something and changes it, or what it is in, in one statement."""
        r, q = self.r, self.r.choice(self.objects)
        xs = r.choice(self.lists())
        if r.random() < 0.15:
            q = r.choice(self.objects)
            return f"{q}.xs{r.choice([f'[{q}.again()] = 9', f'.append({q}.again())', f'[0] += {q}.again()', f' += [{q}.again()]'])}"
        change = f"{xs}.pop()" if r.random() < 0.4 else r.choice([f"{q}.add(1)", f"{xs}.pop()", f"push({xs}, n)", *([f"h[0].beside(h)", "h[-1].beside(h)"] if "h" in self.params else []), *(["kh[0].beside(kh)"] if "kh" in self.local else []), *(["reach(h, 3)", "h.pop().n"] if "h" in self.params else []), *(["len(g.pop())", "g[0].pop()"] if "g" in self.params else [])])
        whole = r.choice([x for x in ("g", "kg") if x in self.params or x in self.local] or [""])
        if whole and r.random() < 0.4:
            copy = r.choice(["{0}.copy()", "list({0})", "{0}[0:]", "({0} + {0})", "{0}"]).format(whole)
            return r.choice([f"n = first_size({copy}, {change})", f"n = 1 if {copy} == [[{change}]] else 0", f"n = len({copy}[{change} * 0])", f"{whole}[{change} * 0].append(1)"])
        look = r.choice([f"both_of({xs}, {change})", f"{q}.both({change})", f"len({xs}) + {change}", f"{q}.n + {change}", f"({xs} + [{change}])[0]", f"[{xs}, [{change}]][0][0]", f"(1 if {xs} == {q}.logged(n) else 0)"])
        return f"n = {look}"

    def block(self, pad: str, depth: int, loop: bool = False) -> list[str]:
        r, out = self.r, []
        for _ in range(r.randint(1, 3)):
            k = r.random()
            if k < 0.12 and depth:
                out += self.counted(pad)
            elif k < 0.2:
                out.append(pad + self.statement_with_uses())
            elif k < 0.6 or not depth:
                out.append(pad + self.change())
            elif k < 0.72:
                out += [f"{pad}if {self.number()} {r.choice(['<', '>=', '=='])} {self.number()}:", *self.block(pad + "    ", depth - 1, loop)]
                if r.random() < 0.4:
                    out += [f"{pad}else:", *self.block(pad + "    ", depth - 1, loop)]
            elif k < 0.9:
                self.made += 1
                xs = self.list_of() if r.random() < 0.6 else r.choice(self.lists())
                each = r.choice([f"for y{self.made} in {xs}:", f"for y{self.made} in {xs}:", f"for i{self.made} in range(2):", f"for y{self.made} in g:" if "g" in self.params else f"for y{self.made} in {xs}:", *(["for q in h:", "for q in h[0:]:"] if "h" in self.params else [])])
                facts = ["a.n == old(a.n)", "len(a.xs) == len(old(a.xs))", "a.xs == old(a.xs)", "n >= 0", "a == old(a)"]
                body = self.block(pad + "    ", depth - 1, True)
                if "q in" in each and r.random() < 0.5:
                    body.append(f"{pad}    {r.choice(['n += q.n', 'q.n += 1', 'q.note(1)', 'n = q.both(1)'])}")
                if r.random() < 0.3:
                    body.append(f"{pad}    break")
                out += [pad + each, *[f"{pad}    invariant({f})" for f in r.sample(facts, r.randint(0, 2))], *body]
            else:
                out += [f"{pad}try:", *self.block(pad + "    ", 0), f"{pad}    {r.choice(['n = a.grab()', 'n = a.xs[n]', self.change()])}", f"{pad}except {r.choice(['ValueError', 'IndexError', 'Exception'])}:", *self.block(pad + "    ", 0)]
                if r.random() < 0.4:
                    out += [f"{pad}finally:", *self.block(pad + "    ", 0)]
        return out


def value(r: random.Random, t: str) -> Any:
    numbers = lambda: [r.randint(-1, 3) for _ in range(r.randint(0, 3))]  # noqa: E731
    match t:
        case "int":
            return r.randint(-1, 3)
        case "Q":
            return base.Q(r.randint(-1, 3), numbers())
        case "list[Q]":
            return [base.Q(r.randint(-1, 3), numbers()) for _ in range(r.randint(1, 2))]
        case "list[list[int]]":
            return [numbers() for _ in range(r.randint(1, 2))]
    return numbers()


PART = '''
    def logged(self, k: int) -> list[int]:
        modifies(self)
        ensures(lambda r: r == [k] and self.n == old(self.n) and len(self.xs) == len(old(self.xs)) + 1 and self.xs[-1] == k and all(self.xs[i] == old(self.xs)[i] for i in range(len(self.xs) - 1)))
        self.xs.append(k)
        return [k]

    def again(self) -> int:
        modifies(self)
        ensures(lambda r: r == 0 and self.n == old(self.n) and self.xs == old(self.xs))
        self.xs = list(self.xs)
        return 0

    def beside(self, h: "list[Q]") -> int:
        modifies(self)
        ensures(lambda r: r == (old(h)[0].n if len(h) > 0 else 0) and self.n == old(self.n) + 1)
        self.n += 1
        return h[0].n if h else 0

'''
START = START.replace("\n\ndef trade(", PART + "\ndef trade(", 1)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=random.randrange(10**6))
    parser.add_argument("--seconds", type=float, default=40)
    args = parser.parse_args()
    # First of all, so that it is known if this is stopped.
    print(f"seed {args.seed}", flush=True)
    # Whether a promise says anything is not looked at here, and takes half the time.
    Run.trivial = lambda self, st: None  # type: ignore[method-assign]
    r, end = random.Random(args.seed), time.monotonic() + args.seconds
    tally: Counter[str] = Counter()
    problems = 0
    while time.monotonic() < end:
        w = Writer(r)
        body = ["    c = Q(2, [n])", "    ys = [3]", *[{"kg": "    kg = [[n], [1, 2]]", "kh": "    kh = [Q(n, [1]), Q(2, [])]"}[x] for x in w.local], *w.block("    ", 2)]
        inputs = {n: value(r, t) for n, t in w.params.items()}
        changed = [n for n in w.params if n != "n"]
        head = f"def f({', '.join(f'{n}: {t}' for n, t in w.params.items())}) -> int:\n" + "".join(f"    requires({base.same(n, v)})\n" for n, v in inputs.items())
        source = START + head + f"    modifies({', '.join(changed)})\nPROMISE\n" + "\n".join(body) + "\n    return n\n"
        failed: Exception | None = None
        try:
            out, after = base.run(source.replace("PROMISE", "").replace("return n\n", "return (n,)\n").replace("-> int:\n    requires(n ==", "-> int:\n    requires(n =="), inputs)
        except base.Skip:
            continue
        except (IndexError, ValueError, TypeError, NameError, AttributeError, base.Broken) as e:
            failed, out, after = e, (0,), inputs
        real = " and ".join([base.same("r", out[0]), *[base.same(n, after[n]) for n in changed]])
        # Whatever is taken for granted wrongly rules out what really happens, which makes the first of these provable.
        claims = [(f"not ({real})", False), (real, True)] if failed is None else [("r != r", False)]
        for claim, right in claims:
            full = source.replace("PROMISE", f"    ensures(lambda r: {claim})")
            try:
                got = next(x for x in check(full, 1000, {"f"}) if x.name == "f")
            except Exception as e:  # noqa: BLE001
                problems += 1
                print(f"\nCRASH: {e!r}\n{full[len(START):]}")
                continue
            tally[f"{'right' if right else 'wrong'}: {got.status}"] += 1
            if got.status == "unsupported":
                tally["refused: " + (got.message or "").split(":")[0][:50]] += 1
                break
            if got.status in ("verified", "conditional") and not right:
                problems += 1
                print(f"\nFALSE PROOF: {failed!r} {out} {after}\n{full[len(START):]}")
            if right and any(x.reason == "false" and not x.abstract and x.kind not in ("none", "invariant") for x in got.failures):
                problems += 1
                print(f"\nWRONG COUNTEREXAMPLE: {got.failures}\n{full[len(START):]}")
    print(f"seed {args.seed}: {problems} problem(s). " + ", ".join(f"{v} {k}" for k, v in tally.most_common(18)))
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
