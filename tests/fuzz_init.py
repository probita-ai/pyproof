"""Writes random classes that are based on each other, and compares proofs with real runs.

    python tests/fuzz_init.py --seed 1 --seconds 40

Mistakes here would be about fields that have no value yet, and about which class a method comes from.
"""

from __future__ import annotations

import argparse
import linecache
import random
import time
from collections import Counter
from typing import Any

from pyproven.runtime import ContractError, holds
from pyproven.verify import check

HEAD = "from dataclasses import dataclass\nfrom pyproven import ensures, modifies, old, raises, requires\n\n\n"
# A number as how often each name is in it. "" is for the constant.
Sum = dict[str, int]


def add(a: Sum, b: Sum, times: int = 1) -> Sum:
    return {k: v for k in {**a, **b} if (v := a.get(k, 0) + times * b.get(k, 0))}


def put_in(a: Sum, values: dict[str, Sum | None]) -> Sum | None:
    out: Sum = {}
    for k, n in a.items():
        v = values.get(k, {k: 1})
        if v is None:
            return None
        out = add(out, v, n)
    return out


def written(a: Sum, old: bool = False) -> str:
    parts = [str(n) if k == "" else f"{n} * {f'old({k})' if old and k.startswith('self.') else k}" for k, n in sorted(a.items())]
    return " + ".join(parts) or "0"


class Writer:
    def __init__(self, r: random.Random) -> None:
        self.r = r
        self.names = ["A", "B", "C"][: r.choice([1, 2, 2, 3, 3])]
        self.data = r.random() < 0.2
        # Each class: its own fields, and what each method makes of all fields and gives back, if that is known.
        self.own = {k: [f"{k.lower()}{i}" for i in range(r.randint(0 if k != "A" else 1, 2))] for k in self.names}
        self.effects: dict[tuple[str, str], tuple[dict[str, Sum | None], Sum | None]] = {}
        self.text: list[str] = []

    def line(self, k: str) -> list[str]:
        return self.names[: self.names.index(k) + 1][::-1]

    def fields(self, k: str) -> list[str]:
        return [f"self.{f}" for c in self.line(k)[::-1] for f in self.own[c]]

    def effect(self, k: str, m: str) -> tuple[dict[str, Sum | None], Sum | None] | None:
        return next((self.effects[c, m] for c in self.line(k) if (c, m) in self.effects), None)

    def sum(self, ready: list[str]) -> Sum:
        r = self.r
        out: Sum = {"": r.randint(-2, 3)} if r.random() < 0.7 else {"n": 1}
        for x in r.sample(ready, min(len(ready), r.randint(0, 2))):
            out = add(out, {x: r.choice([1, 1, 2, -1])})
        return add(out, {})

    def body(self, k: str, m: str) -> tuple[list[str], dict[str, Sum | None], Sum | None]:
        """Statements, with what each field is afterwards in terms of how things were before."""
        r, fields, out = self.r, self.fields(k), []
        init = m == "__init__"
        now: dict[str, Sum | None] = {} if init else {f: {f: 1} for f in fields}
        above = k != "A"
        todo = [f"self.{f}" for f in self.own[k]] if init else r.sample(fields, min(len(fields), r.randint(0, 2)))
        if init and above:
            todo.insert(r.choice([0, 0, 0, len(todo), r.randint(0, len(todo))]), "super")
            if r.random() < 0.03:
                todo.remove("super")
        if init and todo and r.random() < 0.04:
            todo.pop(r.randrange(len(todo)))
        if r.random() < 0.4:
            todo.insert(r.randint(len(todo) // 2, len(todo)), "call")
        if not init and above and r.random() < 0.5:
            todo.insert(r.randint(0, len(todo)), "super")
        if r.random() < 0.15:
            todo.append(r.choice(fields))

        def value() -> tuple[str, Sum | None]:
            ready = [*(list(now) if r.random() < 0.99 else fields), "n"]
            s = self.sum(ready)
            return written(s), put_in(s, now)

        def ran(found: tuple[dict[str, Sum | None], Sum | None] | None, x: Sum | None) -> Sum | None:
            if not found:
                return None
            before = {**now, "n": x}
            for f, s in found[0].items():
                now[f] = None if s is None else put_in(s, before)
            return None if found[1] is None else put_in(found[1], before)

        last: Sum | None = {"": 7}
        for t in todo:
            text, v = value()
            if t == "super":
                if init:
                    out.append(f"super().__init__({text})")
                    ran(self.effect(self.names[self.names.index(k) - 1], m), v)
                else:
                    out.append(f"t = super().{m}({text})")
                    last = ran(self.effect(self.names[self.names.index(k) - 1], m), v)
            elif t == "call":
                lower = ["m0", "m1", "m2"][: 3 if init else int(m[1])]
                if lower and (other := r.choice(lower)) and self.effect(k, other):
                    out.append(f"{'t = ' if not init else ''}self.{other}({text})")
                    last = ran(self.effect(k, other), v)
            elif r.random() < 0.12:
                text2, _ = value()
                out += [f"if n > {r.randint(-1, 2)}:", f"    {t} = {text}", *(["else:", f"    {t} = {text2}"] if r.random() < 0.8 else [])]
                now[t] = None
            else:
                out.append(f"{t} = {text}" if not init or r.random() < 0.5 else f"{t}: int = {text}")
                now[t] = v
        result = None
        if not init:
            text, result = value()
            if last is not None and any(s.startswith("t = ") for s in out) and r.random() < 0.7:
                out.append("return t")
                result = last
            else:
                out.append(f"return {text}")
        return out or ["pass"], now, result

    def classes(self) -> str:
        r = self.r
        for k in self.names:
            base = f"({chr(ord(k) - 1)})" if k != "A" else ""
            lines = ["@dataclass"] if self.data else []
            lines += [f"class {k}{base}:", *[f"    {f}: int" for f in self.own[k]]]
            methods = []
            for m in ["m0", "m1", "m2", *([] if self.data else ["__init__"])]:
                if k != "A" and r.random() < (0.5 if m != "__init__" else 0.1):
                    continue
                body, now, result = self.body(k, m)
                self.effects[k, m] = now, result
                said = [f"{f} == {written(s, True)}" for f, s in now.items() if s is not None and (m == "__init__" or s != {f: 1} or r.random() < 0.5)]
                if m == "__init__":
                    said = [x for x in said if "old(" not in x]
                elif result is not None:
                    said.append(f"r == {written(result, True)}")
                if said and r.random() < 0.05:
                    said[0] += " + 1"
                methods.append([f"    def {m}(self, n: int) -> {'None' if m == '__init__' else 'int'}:", *([] if m == "__init__" else ["        modifies(self)"]), f"        ensures(lambda{'' if m == '__init__' else ' r'}: {' and '.join(said) or ('True' if m == '__init__' else 'r == r')})", *[f"        {x}" for x in body]])
            # In another order than they were made, which changes nothing.
            r.shuffle(methods)
            lines += [x for m in methods for x in ["", *m]] or ["    pass"]
            self.text += [*lines, "", ""]
        return "\n".join(self.text)

    def use(self) -> str:
        r, out = self.r, []
        for v in ("o", "p"):
            k = r.choice(self.names)
            args = ", ".join(str(r.randint(-2, 3)) for _ in self.fields(k)) if self.data else str(r.randint(-2, 3))
            out.append(f"{v} = {k}({args})")
            self.text.append(v + k)
        kinds = {x[0]: x[1:] for x in self.text[-2:]}
        for _ in range(r.randint(0, 4)):
            v = r.choice("op")
            f = r.choice(self.fields(kinds[v])).removeprefix("self.")
            out.append(r.choice([f"{v}.{r.choice(['m0', 'm1', 'm2'])}({r.randint(-1, 3)})", f"{v}.{f} += {v}.m0(1)", f"{v}.{f} = {r.randint(0, 3)}", *(["o = p"] if kinds["o"] == kinds["p"] else [])]))
        out.append("return " + " + ".join(f"{10**i} * {v}.{f.removeprefix('self.')}" for i, (v, f) in enumerate((v, f) for v in "op" for f in self.fields(kinds[v]))))
        return "\n".join(f"    {x}" for x in out)


def one(seed: int, counts: Counter[str]) -> None:
    w = Writer(random.Random(seed))
    source = HEAD + w.classes()
    use = w.use()

    def whole(claim: object) -> str:
        return f"{source}\ndef f() -> int:\n    ensures(lambda r: r == {claim})\n{use}\n"

    names: dict[str, Any] = {}
    exec(compile(whole(0), "<here>", "exec", dont_inherit=True), names)
    try:
        got: int | None = names["f"]()
    except (AttributeError, NameError):
        got = None
    found = {r.name: r.status for r in check(whole(0 if got is None else got), 3000)}
    if got is None and found["f"] == "verified":
        raise AssertionError(f"seed {seed}: this raises an error, but is verified\n{whole(0)}")
    counts["proved" if found["f"] == "verified" else "raises" if got is None else found["f"]] += 1
    if got is not None and found["f"] == "verified":
        wrong = {r.name: r.status for r in check(whole(got + 1), 3000)}["f"]
        if wrong == "verified":
            raise AssertionError(f"seed {seed}: {got + 1} is verified, but the result is {got}\n{whole(got)}")
    counts["methods"] += sum(s == "verified" for s in found.values())
    # Everything that is verified also holds when it runs.
    path = f"/fuzz_init_{seed}.py"
    linecache.cache[path] = (len(source), None, source.splitlines(True), path)
    names = {"__name__": "fuzz"}
    exec(compile(source, path, "exec", dont_inherit=True), names)
    for k in w.names:
        for n in (-2, 0, 1, 3):
            try:
                if w.data:
                    o = names[k](*range(n, n + len(w.fields(k))))
                elif found.get(f"{k}.__init__") == "verified":
                    o = holds(getattr(names[k], "__init__"), new := names[k].__new__(names[k]), n) or new
                    missing = [f for f in w.fields(k) if not hasattr(o, f.removeprefix("self."))]
                    assert not missing, missing
                else:
                    o = names[k].__new__(names[k])
                    for i, f in enumerate(w.fields(k)):
                        setattr(o, f.removeprefix("self."), n + i)
                for m in ("m0", "m1", "m2"):
                    if found.get(f"{k}.{m}") == "verified":
                        holds(getattr(o, m), n)
                        counts["runs"] += 1
            except (ContractError, AttributeError, AssertionError) as e:
                raise AssertionError(f"seed {seed}: {k} with {n}: {type(e).__name__} {e}\n{source}") from e


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--seconds", type=float, default=40)
    a = p.parse_args()
    counts: Counter[str] = Counter()
    end, seed = time.monotonic() + a.seconds, a.seed * 1_000_000
    while time.monotonic() < end:
        one(seed, counts)
        seed += 1
    print(seed - a.seed * 1_000_000, "programs,", dict(counts))
    assert counts["proved"] > (seed - a.seed * 1_000_000) / 20, "too few proofs to mean anything"


if __name__ == "__main__":
    main()
