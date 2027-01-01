"""Writes the docs site to site/. Everything about the library comes from its source, and what is supported from the README.

python scripts/site.py
"""

from __future__ import annotations

import ast
import importlib
import re
import sys
from html import escape
from pathlib import Path

ROOT = Path(__file__).parent.parent
sys.path.insert(0, str(ROOT / "src"))
REPO = "https://github.com/probita-ai/pyproven"
GROUPS = {"lists": "Lists", "ints": "Whole numbers", "strings": "Texts", "dicts": "Dicts and sets"}

# Run when the site is written, so each result is a real one. For functions that change something, the last part is what to show.
EXAMPLES = {
    "index_of": "index_of([4, 7, 7], 7)", "last_index_of": "last_index_of([4, 7, 7], 7)", "index_of_text": 'index_of_text(["a", "b"], "b")', "is_sorted": "is_sorted([1, 2, 2])",
    "binary_search": "binary_search([1, 3, 8], 8)", "maximum": "maximum([3, 9, 4])", "minimum": "minimum([3, 9, 4])", "take": "take([1, 2, 3], 2)", "drop": "drop([1, 2, 3], 2)",
    "reversed_copy": "reversed_copy([1, 2, 3])", "repeated": "repeated(7, 3)", "with_item": "with_item([1, 2, 3], 0, 9)", "inserted": "inserted([1, 2], 1, 9)", "removed": "removed([1, 2, 3], 1)",
    "without": "without([1, 2, 1], 1)", "is_prefix": "is_prefix([1, 2], [1, 2, 3])", "added": "added([1, 2], [10, 20])", "swap": "xs = [1, 2, 3]; swap(xs, 0, 2); xs", "fill": "xs = [1, 2, 3]; fill(xs, 0); xs",
    "reverse": "xs = [1, 2, 3]; reverse(xs); xs", "clamp": "clamp(15, 0, 10)", "sign": "sign(-4)", "distance": "distance(3, 8)", "in_range": "in_range(5, 0, 5)", "is_even": "is_even(6)", "divide_up": "divide_up(7, 3)",
    "round_down_to": "round_down_to(17, 5)", "wrap": "wrap(-1, 5)", "square_root": "square_root(17)", "sum_to": "sum_to(4)", "is_empty": 'is_empty("")', "surround": 'surround("hi", "*")', "first_part": 'first_part("python", 2)',
    "shorten": 'shorten("a long title", 8)', "before": 'before("key=value", "=")', "after": 'after("key=value", "=")', "with_prefix": 'with_prefix("tag", "v")', "with_suffix": 'with_suffix("notes", ".txt")',
    "pad_start": 'pad_start("7", 3, "0")', "pad_end": 'pad_end("ab", 4, ".")', "get_or": 'get_or({"a": 1}, "b", 0)', "count_up": 'd = {"a": 1}; count_up(d, "a"); d', "forget": 'd = {"a": 1, "b": 2}; forget(d, "a"); d',
    "positions": 'positions(["x", "y"])', "to_set": "to_set([1, 2, 1])", "has_repeats": "has_repeats([1, 2, 1])",
}  # fmt: skip

# The tests prove GOOD, and check that BAD gives exactly BAD_OUTPUT.
BAD = """\
from pyproven import ensures

def first_letter(s: str) -> str:
    ensures(lambda r: len(r) == 1)
    return s[0]
"""
BAD_OUTPUT = """\
✗ not proved  first_letter  1/2 goals  app.py:3
    ✗ index: s[0] is in the text  app.py:5
      counterexample: s = ''"""
GOOD = {
    "first": """\
from pyproven import ensures, requires

def first_letter(s: str) -> str:
    requires(s != "")
    ensures(lambda r: len(r) == 1)
    return s[0]
""",
    "loop": """\
from pyproven import ensures, invariant

def index_of(xs: list[int], x: int) -> int | None:
    ensures(lambda r: r is None or xs[r] == x)
    ensures(lambda r: r is not None or x not in xs)
    for i in range(len(xs)):
        invariant(all(xs[j] != x for j in range(i)))
        if xs[i] == x:
            return i
    return None
""",
    "error": """\
from pyproven import ensures, raises

def percent(part: int, whole: int) -> int:
    raises(ValueError, whole <= 0)
    ensures(lambda r: r == part * 100 // whole)
    if whole <= 0:
        raise ValueError("whole must be above 0")
    return part * 100 // whole
""",
}
STATUSES = [
    ("verified", "Every promise is proved, for every allowed input. `always ends` or `may not end` says whether it is also proved to finish."),
    ("not proved", "Something can fail, or the solver could not show that it can't. A `counterexample` is an input that breaks it. A `possible` one is allowed by the contracts and invariants, which may need to say more."),
    ("conditional", "It is proved, but it relies on another function that is not."),
    ("unsupported", "It uses something pyproven does not know. It is refused with the line it is on, never guessed."),
]


def prose(s: str) -> str:
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", escape(s))
    return re.sub(r"\[([^\]]+)\]\((https:[^)\s]+)\)", r'<a href="\2">\1</a>', s)


def readme(title: str) -> str:
    """A section of the README as HTML. Only headings, paragraphs, lists, tables and code are handled."""
    text = (ROOT / "README.md").read_text().split(f"\n## {title}\n", 1)[1].split("\n## ", 1)[0]
    out = []
    for i, part in enumerate(re.split(r"^```\w*\n(.*?)^```$", text, flags=re.S | re.M)):
        if i % 2:
            out.append(f"<pre>{escape(part.rstrip())}</pre>")
            continue
        for block in filter(None, (b.strip() for b in part.split("\n\n"))):
            lines = block.splitlines()
            if block.startswith("### "):
                out.append(f"<h3>{prose(block[4:])}</h3>")
            elif block.startswith("- "):
                out.append("<ul>" + "".join(f"<li>{prose(x[2:])}</li>" for x in lines) + "</ul>")
            elif block.startswith("|"):
                rows = [[c.strip() for c in x.strip("|").split(" | ")] for x in lines if not x.startswith("| ---")]
                out.append('<div class="scroll"><table>' + "".join("<tr>" + "".join(f"<{t}>{prose(c)}</{t}>" for c in r) + "</tr>" for r, t in zip(rows, ["th"] + ["td"] * len(rows))) + "</table></div>")
            else:
                out.append(f"<p>{prose(' '.join(lines))}</p>")
    return "\n".join(out)


def example(group: str, name: str) -> str:
    env = dict(vars(importlib.import_module(f"pyproven.std.{group}")))
    *before, last = EXAMPLES[name].split("; ")
    for line in before:
        exec(line, env)
    return "<pre>" + "\n".join([*map(escape, before), f"{escape(last)}  <i># {escape(repr(eval(last, env)))}</i>"]) + "</pre>"


def functions(group: str) -> list[ast.FunctionDef]:
    return [f for f in ast.parse((ROOT / "src/pyproven/std" / f"{group}.py").read_text()).body if isinstance(f, ast.FunctionDef)]


def written(group: str, x: ast.expr) -> str:
    """The expression as it is in the source."""
    return " ".join((ast.get_source_segment((ROOT / "src/pyproven/std" / f"{group}.py").read_text(), x) or ast.unparse(x)).split())


def article(group: str, f: ast.FunctionDef) -> str:
    found: dict[str, list[str]] = {"requires": [], "modifies": [], "ensures": []}
    for s in f.body:
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call) and isinstance(s.value.func, ast.Name) and s.value.func.id in found:
            for x in s.value.args:
                x = x.body if isinstance(x, ast.Lambda) else x
                # Each part of an `and` is a promise of its own.
                found[s.value.func.id] += (written(group, v) for v in (x.values if isinstance(x, ast.BoolOp) and isinstance(x.op, ast.And) else [x]))

    def items(title: str, xs: list[str]) -> str:
        return f"<h4>{title}</h4><ul>{''.join(f'<li><code>{escape(x)}</code></li>' for x in xs)}</ul>" if xs else ""

    about = ast.get_docstring(f) or {"is_even": "Whether n can be divided by 2.", "maximum": "The largest item.", "minimum": "The smallest item.", "reversed_copy": "A new list with the items in the opposite order.", "is_empty": "Whether there are no characters in it."}[f.name]
    after = "Proved about the result <code>r</code>" if ast.unparse(f.returns or ast.Constant(None)) != "None" else "Proved about what is changed"
    return f"""
<article id="{f.name}" data-find="{escape(f'{f.name} {about}'.lower())}">
<h3><a href="#{f.name}"><code>{escape(f'{f.name}({ast.unparse(f.args)}) -> {ast.unparse(f.returns or ast.Constant(None))}')}</code></a></h3>
<p>{prose(about)} <a class="src" href="{REPO}/blob/main/src/pyproven/std/{group}.py#L{f.lineno}">Source</a></p>
{example(group, f.name)}
{items("Requires", found["requires"])}{items("Changes", found["modifies"])}{items(after, found["ensures"])}
</article>"""


STYLE = """
:root{color-scheme:light dark;--bg:light-dark(#fff,#000);--ink:light-dark(#000,#fff);--soft:light-dark(#555,#aaa);--line:light-dark(#ddd,#333);--field:#ffe27a;--code:light-dark(#f3f3f3,#161616)}
*{box-sizing:border-box;min-width:0}
html{scroll-padding-top:20px}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.55 Inter,system-ui,sans-serif;overflow-x:clip}
a{color:inherit;text-underline-offset:3px}
a:focus-visible,input:focus-visible{outline:3px solid light-dark(#000,#ffe27a);outline-offset:2px}
header{background:var(--field);color:#000;padding:clamp(32px,6vw,80px) max(5vw,16px);display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:32px 5vw;align-items:center}
h1,h2{font-family:"Space Grotesk",Inter,system-ui,sans-serif;line-height:1.05;margin:0}
h1{font-size:clamp(34px,5vw,52px)}
h2{font-size:32px;margin:64px 0 16px}
header p{font-size:18px;max-width:46ch}
header a{display:inline-block;padding:10px 0;margin-right:20px;font-weight:600}
header a:focus-visible{outline-color:#000}
code,pre{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-size:14px}
code{overflow-wrap:anywhere}
pre{overflow-x:auto;background:var(--code);padding:14px 16px;margin:12px 0;line-height:1.6}
pre i{font-style:normal;color:var(--soft)}
header pre{background:#000;color:#fff;margin:0;padding:20px}
header pre b{color:#ffe27a;font-weight:400}
.wrap{display:grid;grid-template-columns:240px minmax(0,1fr);gap:0 5vw;padding:0 max(5vw,16px);max-width:1400px}
nav{position:sticky;top:0;align-self:start;height:100vh;overflow-y:auto;padding:24px 4px}
nav input{width:100%;height:44px;font:inherit;padding:0 12px;border:1px solid var(--ink);border-radius:0;background:var(--bg);color:var(--ink)}
nav b{display:block;margin:20px 0 4px}
nav a{display:block;padding:4px 0;text-decoration:none;overflow-wrap:anywhere}
nav a:hover{text-decoration:underline}
main{padding-bottom:80px;max-width:820px}
main>section:first-child h2{margin-top:40px}
article{border-top:1px solid var(--line);padding:20px 0}
h3{margin:0;font-size:16px}
h3 a{text-decoration:none}
h3 code{font-size:16px}
.guide h3{margin:28px 0 8px;font-size:18px}
h4{margin:14px 0 4px;font-size:15px}
ul{margin:0;padding-left:20px}
.guide li{margin:6px 0}
.src{color:var(--soft);font-size:14px}
article:target{box-shadow:-12px 0 0 var(--bg),-16px 0 0 var(--field)}
dl{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,4fr);gap:10px 24px}
dd{margin:0}
.scroll{overflow-x:auto}
table{border-collapse:collapse;width:100%}
td:first-child code{white-space:nowrap}
th,td{text-align:left;vertical-align:top;padding:10px 16px 10px 0;border-bottom:1px solid var(--line)}
[hidden]{display:none!important}
@media(max-width:760px){header,.wrap{grid-template-columns:minmax(0,1fr)}nav{position:static;height:auto;padding-bottom:0}nav div{columns:2;max-height:45vh;overflow-y:auto}nav b{break-after:avoid}dl{grid-template-columns:minmax(0,1fr);gap:2px}dd{margin-bottom:12px}table{min-width:520px}}
"""
SCRIPT = """
const find = document.getElementById("find"), none = document.getElementById("none");
const items = [...document.querySelectorAll("article")];
const filter = () => {
  const words = find.value.toLowerCase().split(/\\s+/).filter(Boolean);
  let shown = 0;
  for (const a of items) {
    a.hidden = !words.every((w) => a.dataset.find.includes(w));
    document.querySelector('[data-for="' + a.id + '"]').hidden = a.hidden;
    if (!a.hidden) shown++;
  }
  for (const s of document.querySelectorAll(".group, nav section")) s.hidden = !s.querySelector("article:not([hidden]), a:not([hidden])[data-for]");
  for (const s of document.querySelectorAll(".guide")) s.hidden = words.length > 0;
  none.hidden = shown > 0;
};
find.addEventListener("input", filter);
// A link to something the search has hidden clears the search first.
document.querySelector("nav").addEventListener("click", (e) => {
  const link = e.target.closest("a"), target = link && document.querySelector(link.getAttribute("href"));
  if (target && target.hidden) { find.value = ""; filter(); }
});
addEventListener("keydown", (e) => { if (e.key === "/" && document.activeElement !== find) { e.preventDefault(); find.focus(); } });
"""


def page() -> str:
    all_ = {g: functions(g) for g in GROUPS}
    count = sum(map(len, all_.values()))

    def code(name: str) -> str:
        return f"<pre>{escape(GOOD[name].rstrip())}</pre>"

    guide = {
        "start": ("Get started", f"""
<p>Needs Python 3.11 or later.</p>
<pre>pip install pyproven</pre>
<p>Write what a function promises at the top of it, then check the file:</p>
<pre>{escape(BAD.rstrip())}</pre>
<pre>$ pyproven check app.py
{escape(BAD_OUTPUT)}</pre>
<p>The promise is that the result has one character. For an empty text, there is no first letter. So say that callers must not pass one, and it is proved:</p>
{code("first")}
<p>Now every checked function that calls <code>first_letter</code> must prove that its text is not empty.</p>"""),
        "contracts": ("Contracts", readme("Contracts") + f"""
<h3>Loops</h3>
<p>The solver doesn't run a loop. It needs to know what stays true on every round, which you say with <code>invariant</code>:</p>
{code("loop")}
<h3>Errors</h3>
<p><code>raises</code> says exactly when an error is raised. Functions that call this one must prove that it isn't, handle it with <code>try</code>, or say that they raise it too:</p>
{code("error")}"""),
        "results": ("Results", "<dl>" + "".join(f"<dt><code>{escape(a)}</code></dt><dd>{prose(b)}</dd>" for a, b in STATUSES) + "</dl><h3>What is checked</h3>" + readme("What it checks")),
        "commands": ("Commands and GitHub", readme("Commands")),
        "supported": ("What it supports", readme("What it supports")),
        "handled": ("Errors that are handled", readme("Errors that are handled")),
        "classes": ("Classes and methods", readme("Classes and methods")),
        "generic": ("Any type, and functions as arguments", readme("Any type, and functions as arguments")),
        "async": ("Functions that wait", readme("Functions that wait")),
        "files": ("Other files", readme("Other files")),
        "limits": ("Limits", "<p>A proof relies on these:</p>" + readme("Limits")),
        "library": ("Use the library", f"""
<p><code>pyproven.std</code> has {count} functions. Each is proved to do what its contract says and to always end, as long as what it requires holds. That is not checked when your program runs.</p>
<p>You can use them without writing contracts yourself. If you do write them, the checker relies on everything these functions promise.</p>
<pre>from pyproven.std.lists import index_of
from pyproven.std.ints import clamp

index_of([4, 7], 7)  <i># 1</i>
clamp(15, 0, 10)  <i># 10</i></pre>
<p>Lists, dicts and sets here hold whole numbers, and keys are texts, because they were written before generic functions were supported.</p>"""),
    }  # fmt: skip
    first = ["start", "contracts", "results", "commands", "supported", "handled", "classes", "generic", "async", "files", "limits"]
    section = lambda k: f'<section id="{k}" class="guide">\n<h2>{guide[k][0]}</h2>{guide[k][1]}\n</section>'  # noqa: E731
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>pyproven documentation</title>
<meta name="description" content="Prove your Python functions correct. Contracts, commands and a library of proved functions.">
<style>{STYLE}</style>
</head>
<body>
<header>
<div>
<h1>Prove your Python functions correct</h1>
<p>Say what a function needs and what it promises. pyproven proves the promise for every allowed input, or shows you an input that breaks it.</p>
<p><a href="{REPO}">GitHub</a><a href="https://pypi.org/project/pyproven/">PyPI</a><a href="https://probita-ai.github.io/tsproof/">For TypeScript</a></p>
</div>
<pre>{escape(BAD.split(chr(10), 2)[2].rstrip())}

<b>{escape(BAD_OUTPUT)}</b></pre>
</header>
<div class="wrap">
<nav aria-label="Contents">
<input id="find" type="search" placeholder="Search functions" aria-label="Search functions" autocomplete="off">
<p id="none" role="status" hidden>No function matches.</p>
<div>
<b>Guide</b>{"".join(f'<a href="#{k}">{v[0]}</a>' for k, v in guide.items())}<a href="#later">Not there yet</a>
{"".join(f'<section><b>{t}</b>' + "".join(f'<a href="#{f.name}" data-for="{f.name}">{f.name}</a>' for f in all_[g]) + "</section>" for g, t in GROUPS.items())}
</div>
</nav>
<main>
{"".join(map(section, first))}
{section("library")}
{"".join(f'<section class="group"><h2 id="group-{g}">{t}</h2><p><code>from pyproven.std.{g} import …</code></p>' + "".join(article(g, f) for f in all_[g]) + "</section>" for g, t in GROUPS.items())}
<section id="later" class="guide">
<h2>Not there yet</h2>
<p>pyproven is early work. <a href="{REPO}/issues/1">This list</a> shows what is done and what is planned. To ask for something or report a mistake, <a href="{REPO}/issues/new">open an issue</a>.</p>
</section>
</main>
</div>
<script>{{{SCRIPT}}}</script>
</body>
</html>
"""


if __name__ == "__main__":
    out = ROOT / "site"
    out.mkdir(exist_ok=True)
    (out / "index.html").write_text(page())
    (out / ".nojekyll").write_text("")
