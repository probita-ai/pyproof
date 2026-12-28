"""Proved functions on texts."""

from pyproven import ensures, invariant, requires


def is_empty(s: str) -> bool:
    ensures(lambda r: r == (s == ""))
    return len(s) == 0


def surround(s: str, mark: str) -> str:
    """The text with the mark on both sides."""
    ensures(lambda r: r == mark + s + mark and len(r) == len(s) + 2 * len(mark))
    return f"{mark}{s}{mark}"


def first_part(s: str, n: int) -> str:
    """At most n characters from the start."""
    requires(n >= 0)
    ensures(lambda r: len(r) == min(n, len(s)) and s.startswith(r))
    return s[:n]


def shorten(s: str, n: int) -> str:
    """The text if it has at most n characters, and otherwise its start with "..." after it."""
    requires(n >= 3)
    ensures(lambda r: len(r) <= n and (r == s or (len(s) > n and r.endswith("..."))))
    return s if len(s) <= n else s[: n - 3] + "..."


def before(s: str, mark: str) -> str:
    """What comes before the first mark, or the whole text if there is none."""
    ensures(lambda r: s.startswith(r) and (mark in s or r == s))
    i = s.find(mark)
    return s if i < 0 else s[:i]


def after(s: str, mark: str) -> str:
    """What comes after the first mark, or an empty text if there is none."""
    ensures(lambda r: s.endswith(r) and (mark in s or r == ""))
    i = s.find(mark)
    if i < 0:
        return ""
    end = i + len(mark)
    assert s == s[:end] + s[end:]
    return s[end:]


def with_prefix(s: str, prefix: str) -> str:
    """The text, with the prefix added unless it is there already."""
    ensures(lambda r: r.startswith(prefix) and (r == s or r == prefix + s))
    return s if s.startswith(prefix) else prefix + s


def with_suffix(s: str, suffix: str) -> str:
    """The text, with the suffix added unless it is there already."""
    ensures(lambda r: r.endswith(suffix) and (r == s or r == s + suffix))
    return s if s.endswith(suffix) else s + suffix


def pad_start(s: str, n: int, fill: str) -> str:
    """The text, with one character repeated before it until it has n characters."""
    requires(len(fill) == 1)
    ensures(lambda r: len(r) == max(n, len(s)) and r.endswith(s))
    out = s
    for i in range(len(s), n):
        invariant(len(out) == max(i, len(s)) and out.endswith(s))
        out = fill + out
    return out


def pad_end(s: str, n: int, fill: str) -> str:
    """The text, with one character repeated after it until it has n characters."""
    requires(len(fill) == 1)
    ensures(lambda r: len(r) == max(n, len(s)) and r.startswith(s))
    out = s
    for i in range(len(s), n):
        invariant(len(out) == max(i, len(s)) and out.startswith(s))
        out = out + fill
    return out
