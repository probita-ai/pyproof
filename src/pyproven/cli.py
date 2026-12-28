"""The command line: `pyproven check <files or folders>`."""

from __future__ import annotations

import argparse
import json
import os
from dataclasses import asdict
from importlib.metadata import version
from pathlib import Path

from .audit import audit
from .diff import at_revision, compare
from .verify import Failure, Report, check

MARKS = {"verified": "✓", "conditional": "~", "not proved": "✗", "unsupported": "✗"}


def shown(path: Path | str) -> str:
    """A path on one line, whatever is in its name, so that it cannot pass for other output."""
    return "".join(c if c.isprintable() else ascii(c)[1:-1] for c in str(path))


def say(lines: str) -> None:
    """Print lines whose parts may come from a checked file. What cannot be printed is written as an escape."""
    for x in lines.split("\n"):
        x = shown(x)
        # GitHub would take a line that starts with `::`, or has `##[` in it, as a command.
        if on_github():
            x = x.replace("##[", "#\\x23[").replace("::", ":\\x3a")
        print(x)


def on_github() -> bool:
    return bool(os.environ.get("GITHUB_ACTIONS")) or "--github" in COMMAND


COMMAND: list[str] = []


def explain(f: Failure) -> list[str]:
    if f.reason == "contradiction":
        return ["no input satisfies this, so everything about it would be true"]
    if f.reason == "trivial":
        return ["this holds for every result, so it promises nothing"]
    if f.reason == "undecided":
        return ["the solver could not decide this in time; try a stronger invariant or a longer --timeout"]
    if not f.example and f.result is None:
        return []
    values = [f"{k} = {v}" for k, v in f.example.items()] + ([f"result = {f.result}"] if f.result is not None else [])
    return [("possible, as far as the invariants and contracts say: " if f.abstract else "counterexample: ") + ", ".join(values)]


def text(path: Path, r: Report) -> str:
    goals = f"{r.proved}/{r.goals} goals"
    ending = "" if r.status != "verified" else ", always ends" if r.terminates else ", may not end"
    lines = [f"{MARKS[r.status]} {r.status:<11} {r.name}  {goals}{ending}  {shown(path)}:{r.line}"]
    if r.message:
        lines.append(f"    {shown(path)}:{r.message_line or r.line}  {shown(r.message)}")
    for f in r.failures:
        lines.append(f"    ✗ {f.kind}: {shown(f.text)}  {shown(path)}:{f.line}")
        lines += [f"      {x}" for x in explain(f)]
    return "\n".join(lines)


def annotate(path: Path, line: int, message: str) -> None:
    """GitHub shows these on the lines of a pull request."""
    def safe(s: str) -> str:
        return s.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")

    where = os.path.relpath(path.resolve(), Path(os.environ.get("GITHUB_WORKSPACE") or ".").resolve())
    print(shown(f"::error file={safe(where).replace(':', '%3A').replace(',', '%2C')},line={line},title=pyproven::{safe(message)}").replace("##[", "#%23["))


def python_files(paths: list[Path]) -> list[Path]:
    files: list[Path] = []
    for p in paths:
        if p.is_dir():
            files += sorted(x for x in p.rglob("*.py") if not any(part.startswith(".") for part in x.relative_to(p).parts))
        else:
            files.append(p)
    return list(dict.fromkeys(files))


def run_diff(args: argparse.Namespace) -> int:
    errors, rows = [], []
    try:
        before = at_revision(args.paths, args.base)
    except ValueError as e:
        say(f"error {shown(str(e))}")
        return 1
    for file, source in sorted(before.items()):
        try:
            rows += [(file, c) for c in compare(source, file.read_bytes() if file.exists() else None, args.timeout)]
        except (OSError, SyntaxError, ValueError) as e:
            errors.append((file, str(e)))
    ok = not errors and all(c.status == "ok" for _, c in rows)
    if args.json:
        print(json.dumps({"schema": 1, "ok": ok, "functions": [{"file": str(p), "status": c.status, **asdict(c)} for p, c in rows], "errors": [f"{p}: {e}" for p, e in errors]}, indent=2).replace("##[", "#\\u0023["))
        return 0 if ok else 1
    for p, c in rows:
        say(f"{'✓' if c.status == 'ok' else '✗'} {c.status:<6} {c.name}  {shown(os.path.relpath(p))}:{c.line}")
        for f in c.findings:
            say(f"    {shown(f.message)}")
            if f.example:
                say("      for example " + ", ".join(f"{k} = {v}" for k, v in f.example.items()))
            if args.github:
                annotate(p, c.line, f"{c.name}: {f.message}")
    for p, e in errors:
        say(f"error {shown(os.path.relpath(p))}: {shown(e)}")
        if args.github:
            annotate(p, 1, e)
    say(f"\n{'PASS' if ok else 'FAIL'}  {len(rows)} contracts compared with {shown(args.base)}")
    return 0 if ok else 1


def run_audit(args: argparse.Namespace) -> int:
    ok, results = True, []
    for path in python_files(args.paths):
        try:
            results += [(path, a) for a in audit(path.read_bytes(), args.timeout)]
        except (OSError, SyntaxError, ValueError) as e:
            ok = False
            say(f"error {shown(path)}: {shown(str(e))}")
    ok &= bool(results) and not any(s.example for _, a in results for s in a.survivors)
    if args.json:
        print(json.dumps({"schema": 1, "ok": ok, "functions": [{"file": str(p), **asdict(a)} for p, a in results]}, indent=2).replace("##[", "#\\u0023["))
        return 0 if ok else 1
    for path, a in results:
        say(f"{'✗' if any(s.example for s in a.survivors) else '✓'} {a.name}  {a.caught}/{a.tried} changes caught, {a.harmless} harmless  {shown(path)}:{a.line}")
        for s in a.survivors:
            say(f"    line {s.line}: {s.source} ({s.change}) still meets the contract")
            say("      but the result differs for " + ", ".join(f"{k} = {v}" for k, v in s.example.items()) if s.example else "      it may make no difference; look at this one yourself")
    say(f"\n{'PASS' if ok else 'FAIL'}")
    return 0 if ok else 1


def main(argv: list[str] | None = None) -> int:
    solver = version("z3-solver")
    parser = argparse.ArgumentParser(prog="pyproven", description="Prove that Python functions meet their contracts.")
    parser.add_argument("--version", action="version", version=f"pyproven {version('pyproven')}, z3-solver {solver}")
    commands = parser.add_subparsers(dest="command", required=True)
    c = commands.add_parser("check", help="exit with 0 only if everything is proved")
    c.add_argument("paths", nargs="+", type=Path)
    c.add_argument("--timeout", type=int, default=10_000, metavar="MS", help="time for each goal (default 10000)")
    c.add_argument("--json", action="store_true", help="print a JSON report")
    c.add_argument("--github", action="store_true", help="also print annotations for GitHub")
    d = commands.add_parser("diff", help="fail if a contract is weaker than at a git revision")
    d.add_argument("paths", nargs="+", type=Path)
    d.add_argument("--base", required=True, metavar="REF", help="the revision to compare with, such as main")
    d.add_argument("--github", action="store_true", help="also print annotations for GitHub")
    a = commands.add_parser("audit", help="find contracts too weak to notice a changed body")
    a.add_argument("paths", nargs="+", type=Path)
    for x in (d, a):
        x.add_argument("--timeout", type=int, default=10_000, metavar="MS", help="time for each goal (default 10000)")
        x.add_argument("--json", action="store_true", help="print a JSON report")
    args = parser.parse_args(argv)
    COMMAND[:] = ["--github"] if getattr(args, "github", False) else []
    if args.command != "check":
        return run_diff(args) if args.command == "diff" else run_audit(args)

    errors, found = [], []
    for path in python_files(args.paths):
        try:
            found += [(path, r) for r in check(path.read_bytes(), args.timeout)]
        except (OSError, SyntaxError, ValueError) as e:
            errors.append(f"{path}: {e}")
    if not found and not errors:
        errors.append("no functions with contracts found")
    ok = not errors and all(r.status == "verified" for _, r in found)
    if args.json:
        print(json.dumps({"schema": 1, "solver": f"z3-solver {solver}", "ok": ok, "functions": [{"file": str(p), **asdict(r)} for p, r in found], "errors": errors}, indent=2).replace("##[", "#\\u0023["))
        return 0 if ok else 1
    for path, r in found:
        say(text(path, r))
        if args.github and r.status != "verified":
            if r.message:
                annotate(path, r.message_line or r.line, f"{r.name}: {r.message}")
            for f in r.failures:
                annotate(path, f.line, f"{r.name}: {f.kind}: {f.text}. {' '.join(explain(f))}".strip())
    for e in errors:
        say(f"error {shown(e)}")
    counts = {s: sum(r.status == s for _, r in found) for s in MARKS}
    summary = ", ".join(f"{n} {s}" for s, n in counts.items() if n or s == "verified")
    say(f"\n{'PASS' if ok else 'FAIL'}  {summary}  (z3-solver {solver})")
    return 0 if ok else 1
