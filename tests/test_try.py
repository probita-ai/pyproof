"""`try`. Names work as in test_verify, and `test_real_runs` compares with what Python does."""

import itertools

import pytest
from test_verify import wrong

HEAD = "from pyproven import decreases, ensures, invariant, modifies, old, raises, requires\n"
ROOT = """
def ok_root(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    if n < 0:
        raise ValueError("below 0")
    return n
"""


def bad(source: str) -> list[str]:
    return wrong(ROOT + source, HEAD)


def test_errors_of_python() -> None:
    assert bad("""
def ok_key(d: dict[str, int], k: str) -> int:
    ensures(lambda r: r == (d[k] if k in d else 0))
    try:
        return d[k]
    except KeyError:
        return 0
def ok_index(xs: list[int], i: int) -> int | None:
    ensures(lambda r: r is None or r in xs)
    ensures(lambda r: r is not None or i >= len(xs) or i < -len(xs))
    try:
        return xs[i]
    except IndexError:
        return None
def ok_divide(a: int, b: int) -> int:
    ensures(lambda r: r == (0 if b == 0 else a // b))
    try:
        r = a // b
    except ArithmeticError:
        r = 0
    return r
def ok_pop(xs: list[int]) -> int:
    modifies(xs)
    ensures(lambda r: len(xs) == max(len(old(xs)) - 1, 0))
    try:
        return xs.pop()
    except (KeyError, IndexError):
        return -1
def ok_remove(s: set[int], x: int) -> bool:
    modifies(s)
    ensures(lambda r: x not in s and r == (x in old(s)))
    try:
        s.remove(x)
    except LookupError:
        return False
    else:
        return True
def ok_delete(d: dict[int, int], k: int) -> None:
    modifies(d)
    ensures(lambda: k not in d)
    try:
        del d[k]
    except KeyError:
        pass
def ok_text(s: str) -> str:
    ensures(lambda r: len(r) == 1)
    try:
        return s[3]
    except IndexError:
        return "?"
def bad_key_other(d: dict[str, int], k: str) -> int:
    ensures(lambda r: r == 0 or k in d)
    try:
        return d[k]
    except IndexError:
        return 0
def bad_ensures_handler(d: dict[str, int], k: str) -> int:
    ensures(lambda r: k not in d or r == d[k])
    ensures(lambda r: r > 0)
    try:
        return d[k]
    except KeyError:
        return 1
def bad_none(x: int | None) -> int:
    ensures(lambda r: r == 0 or x is not None)
    try:
        return x + 1
    except Exception:
        return 0
""") == []


def test_errors_of_functions() -> None:
    assert bad("""
def ok_or_zero(n: int) -> int:
    ensures(lambda r: r == max(n, 0))
    try:
        return ok_root(n)
    except ValueError:
        return 0
def ok_other_error(n: int) -> int:
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        raise KeyError(f"no {n}: {e} {e!r}", "x" + str(e), e) from e
def ok_again(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except Exception:
        raise
def ok_own_raise(n: int) -> int:
    ensures(lambda r: r == (1 if n > 3 else 2))
    try:
        if n > 3:
            raise KeyError
        return 2
    except LookupError:
        return 1
def ok_first_handler(n: int) -> int:
    ensures(lambda r: r == (1 if n < 0 else n))
    try:
        return ok_root(n)
    except (KeyError, ValueError):
        return 1
    except Exception:
        return 2
def ok_nested(n: int) -> int:
    ensures(lambda r: r == (7 if n < 0 else n))
    try:
        try:
            return ok_root(n)
        except KeyError:
            return 5
        except ValueError:
            raise IndexError from None
    except IndexError:
        return 7
def ok_first_error(a: int, b: int) -> int:
    ensures(lambda r: r == (a + b if a >= 0 and b >= 0 else 1 if a < 0 else 2))
    x = 1
    try:
        x = ok_root(a) + x * 0
        x = 2
        x = a + ok_root(b)
    except ValueError:
        return x
    return x
def bad_raises_else(n: int) -> int:
    ensures(lambda r: r == r + 0 and r >= 0)
    try:
        pass
    except ValueError:
        return 0
    else:
        return ok_root(n)
def bad_raises_handler(n: int) -> int:
    ensures(lambda r: r >= 0)
    try:
        return ok_root(n)
    except ValueError:
        return ok_root(n)
def bad_raises_never(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r >= 0)
    try:
        return ok_root(n)
    except ValueError:
        return 0
def no_unsaid_again(n: int) -> int:
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError:
        raise
""") == []


def test_what_an_error_leaves() -> None:
    assert bad("""
def ok_push(xs: list[int], n: int) -> None:
    modifies(xs)
    raises(ValueError, n < 0)
    ensures(lambda: len(xs) == len(old(xs)) + 1)
    xs.append(n)
    if n < 0:
        raise ValueError
def bad_ensures_left(xs: list[int], n: int) -> None:
    modifies(xs)
    ensures(lambda: n >= 0 or len(xs) == len(old(xs)))
    try:
        ok_push(xs, n)
    except ValueError:
        pass
def ok_cleared(xs: list[int], n: int) -> None:
    modifies(xs)
    ensures(lambda: n >= 0 or len(xs) == 0)
    try:
        ok_push(xs, n)
    except ValueError:
        xs.clear()
def ok_changed_before(xs: list[int], d: dict[int, int]) -> int:
    modifies(xs)
    ensures(lambda r: len(xs) == len(old(xs)) + (1 if 5 in d else 2))
    try:
        xs.append(1)
        n = d[5]
    except KeyError:
        xs.append(2)
        n = 0
    return n
def bad_ensures_before(xs: list[int], d: dict[int, int]) -> None:
    modifies(xs)
    ensures(lambda: 5 in d or len(xs) == len(old(xs)))
    try:
        xs.append(d[1] if 1 in d else 0)
        xs.append(d[5])
    except KeyError:
        pass
def no_not_said(xs: list[int], n: int) -> int:
    ensures(lambda r: r == 0)
    try:
        ok_push(xs, n)
    except ValueError:
        pass
    return 0
def bad_ensures_shared(xs: list[int]) -> list[int]:
    modifies(xs)
    ensures(lambda r: len(r) == len(xs) and len(xs) == len(old(xs)))
    ys = [0]
    try:
        ys = xs
        zs = ys[len(ys)]
    except IndexError:
        ys.append(1)
    return list(ys)
""") == []


def test_loops() -> None:
    assert bad("""
def ok_sum(xs: list[int]) -> int:
    ensures(lambda r: r >= 0)
    t = 0
    for x in xs:
        invariant(t >= 0)
        try:
            t += ok_root(x)
        except ValueError:
            continue
    return t
def ok_find(d: dict[int, int], ks: list[int]) -> int:
    ensures(lambda r: r == -1 or r in ks)
    for k in ks:
        try:
            v = d[k]
        except KeyError:
            continue
        else:
            return k
    return -1
def ok_out(xs: list[int]) -> int:
    ensures(lambda r: r == -1 or (0 <= r < len(xs) and xs[r] < 0))
    i = 0
    try:
        for i in range(len(xs)):
            ok_root(xs[i])
    except ValueError:
        return i
    return -1
def ok_until_empty(xs: list[int]) -> int:
    modifies(xs)
    ensures(lambda r: r >= 0 and len(xs) == 0)
    n = 0
    try:
        while True:
            invariant(n >= 0)
            decreases(len(xs))
            xs.pop()
            n += 1
    except IndexError:
        return n
def bad_ensures_changed(xs: list[int]) -> int:
    modifies(xs)
    ensures(lambda r: len(xs) == len(old(xs)) - 1 or len(old(xs)) == 0)
    try:
        while True:
            invariant(len(xs) <= len(old(xs)))
            decreases(len(xs))
            xs.pop()
    except IndexError:
        return 0
def bad_invariant(xs: list[int]) -> int:
    ensures(lambda r: r >= 0)
    t = 0
    for x in xs:
        invariant(t >= 0)
        try:
            t += ok_root(x)
        except ValueError:
            t = -1
    return max(t, 0)
def bad_decreases(n: int) -> int:
    ensures(lambda r: r <= 0)
    while n > 0:
        decreases(n)
        try:
            n = ok_root(n - 2)
        except ValueError:
            pass
    return min(n, 0)
""") == []


def test_what_is_refused() -> None:
    assert bad("""
def no_finally(n: int) -> int:
    ensures(lambda r: r == n)
    try:
        return n
    finally:
        return 3
def no_bare(n: int) -> int:
    ensures(lambda r: r == n)
    try:
        return n
    except:
        return 0
def no_base(n: int) -> int:
    ensures(lambda r: r == n)
    try:
        return n
    except BaseException:
        return 0
def no_use(n: int) -> int:
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        x = e
        return n
def no_after(n: int) -> int:
    ensures(lambda r: r == n)
    e = 1
    try:
        n = ok_root(n)
    except ValueError as e:
        pass
    return n + e - 1
def no_name_twice(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        try:
            ok_root(-1)
        except ValueError as e:
            pass
        raise ValueError(e)
def no_name_in_loop(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        for i in range(2):
            if i == 1:
                raise ValueError(e)
            try:
                ok_root(-1)
            except ValueError as e:
                pass
        raise ValueError
def no_error_as_text(n: int) -> int:
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        raise KeyError("x" + e)
def no_error_item(n: int) -> int:
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        raise KeyError(e[0])
def no_error_key(n: int, d: dict[str, int]) -> int:
    requires("?" in d)
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        raise KeyError(d[e])
def bad_key_text(n: int, d: dict[str, int]) -> int:
    requires("?" in d)
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        raise KeyError(d[str(e)])
def no_name_of_inner(n: int) -> int:
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        try:
            return ok_root(n)
        except ValueError as e:
            raise IndexError
    except IndexError:
        raise KeyError(f"{e}")
def no_name_of_inner_from(n: int) -> int:
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        try:
            return ok_root(n)
        except ValueError as e:
            raise IndexError
    except IndexError:
        raise KeyError from e
def no_variable_of_inner(n: int) -> int:
    ensures(lambda r: r == n or r == 5)
    try:
        try:
            return ok_root(n)
        except ValueError as e:
            e = 5
            raise IndexError
    except IndexError:
        return e
def no_outer_name_taken(n: int) -> int:
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        try:
            try:
                ok_root(-1)
            except ValueError as e:
                raise IndexError
        except IndexError:
            pass
        raise KeyError(e)
def ok_outer_name(n: int) -> int:
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    except ValueError as e:
        try:
            ok_root(-1)
        except ValueError as g:
            pass
        raise KeyError(e)
def no_raise_alone(n: int) -> int:
    ensures(lambda r: r == n)
    raise
def no_assert(n: int) -> int:
    ensures(lambda r: r == (n if n >= 0 else 0))
    try:
        assert ok_root(n) == n
    except ValueError:
        return 0
    return n
def no_assert_key(d: dict[int, int]) -> int:
    ensures(lambda r: r == (1 if 1 in d else 0))
    requires(1 not in d or d[1] == 1)
    try:
        assert d[1] == 1
    except KeyError:
        return 0
    return 1
def bad_division_all(xs: list[int]) -> int:
    ensures(lambda r: r >= 0)
    try:
        return 1 if any(10 // x == 5 for x in xs) else 0
    except ZeroDivisionError:
        return 2
def bad_key_contract(d: dict[int, int]) -> int:
    ensures(lambda r: r == 0)
    try:
        for i in range(2):
            invariant(d[1] == d[1])
    except KeyError:
        pass
    return 0
""") == []


def test_errors_that_cannot_come() -> None:
    blocks = "".join("    try:\n        t += d['a'] + d['b'] + d['c'] + d['d'] + d['e']\n    except KeyError:\n        pass\n" for _ in range(4))
    assert bad(f"""
def ok_new(d: dict[str, int]) -> list[int]:
    ensures(lambda r: len(r) == 1)
    t = 0
{blocks}    return [t]
def ok_never(xs: list[int]) -> list[int]:
    ensures(lambda r: len(r) == 1)
    d = {{1: 2}}
    try:
        return [d[1]]
    except KeyError:
        return xs
def ok_use(d: dict[str, int], xs: list[int]) -> int:
    ensures(lambda r: r == 4)
    a, b = ok_new(d), ok_never(xs)
    a.append(1)
    b.append(1)
    return len(a) + len(b)
""") == []


def test_texts_of_errors_differ() -> None:
    """`str(e)` and `repr(e)` are two texts, and so are those of two errors."""
    assert bad("""
def bad_division_same(d: dict[str, int], k: str) -> int:
    raises(ValueError, k not in d)
    try:
        return d[k]
    except KeyError as e:
        raise ValueError("missing" if len(str(e)) == len(repr(e)) else str(1 // 0))
def bad_division_format(d: dict[str, int], k: str) -> int:
    raises(ValueError, k not in d)
    try:
        return d[k]
    except KeyError as e:
        raise ValueError("missing" if f"{e}" == f"{e!r}" else str(1 // 0))
def ok_both(d: dict[str, int], k: str) -> int:
    raises(ValueError, k not in d)
    try:
        return d[k]
    except KeyError as e:
        raise ValueError(f"{e} {e!r}" + str(e))
""") == []


def test_hard_arithmetic_ends() -> None:
    """Whether `pick` gives a new list is looked at with a time limit too."""
    import subprocess
    import sys

    code = HEAD + """
def pick(a: int, b: int, c: int, d: dict[int, int]) -> list[int]:
    requires(a * a * a + b * b * b + c * c * c == 42)
    ensures(lambda r: len(r) == 1)
    try:
        return [d[a]]
    except KeyError:
        return [0]
def use(d: dict[int, int]) -> int:
    ensures(lambda r: r == 2)
    x = pick(1, 2, 3, d)
    x.append(1)
    return len(x)
"""
    # In a process of its own, so that a solver that does not stop fails the test.
    subprocess.run([sys.executable, "-c", f"from pyproven.verify import check; check({code!r}, 500)"], check=True, timeout=30)


def test_finally() -> None:
    assert bad("""
def ok_order(xs: list[int], d: dict[int, int], k: int) -> int:
    modifies(xs)
    ensures(lambda r: r == (d[k] if k in d else 0) and len(xs) == len(old(xs)) + 1)
    try:
        return d[k]
    except KeyError:
        return 0
    finally:
        xs.append(1)
def ok_value_first(n: int) -> int:
    ensures(lambda r: r == n)
    try:
        return n
    finally:
        n = 9
def bad_ensures_same_list(d: dict[int, int]) -> list[int]:
    ensures(lambda r: len(r) == 1)
    xs = [1]
    try:
        return xs
    finally:
        xs.append(2)
def ok_same_list(d: dict[int, int]) -> list[int]:
    ensures(lambda r: len(r) == 2)
    xs = [1]
    try:
        return xs
    finally:
        xs.append(2)
def no_packed(n: int) -> tuple[list[int], int]:
    ensures(lambda r: len(r[0]) == 1)
    xs = [1]
    try:
        return xs, n
    finally:
        xs.append(2)
def ok_raise(xs: list[int], n: int) -> int:
    raises(ValueError, n < 0)
    modifies(xs)
    ensures(lambda r: r == n and len(xs) == len(old(xs)) + 1)
    try:
        if n < 0:
            raise ValueError("below 0")
    finally:
        xs.append(n)
    return n
def bad_raises_hidden(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    try:
        if n < 0:
            raise ValueError("below 0")
    except ValueError:
        pass
    finally:
        n += 0
    return n
def ok_outer(n: int) -> int:
    ensures(lambda r: r == (12 if n < 0 else 1))
    x = 0
    try:
        try:
            x = ok_root(n)
        finally:
            x = 2
    except ValueError:
        return x + 10
    return 1
def ok_call(xs: list[int], n: int) -> int:
    raises(ValueError, n < 0)
    modifies(xs)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    finally:
        xs.clear()
def bad_index_after(xs: list[int], n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    y = 0
    try:
        return ok_root(n)
    finally:
        y = xs[0]
def bad_key_here(d: dict[int, int]) -> int:
    ensures(lambda r: r == 2)
    y = 0
    try:
        y = d[1]
    finally:
        y = 2
    return y
def ok_loop(xs: list[int]) -> int:
    ensures(lambda r: r == len(xs))
    n = 0
    for i in range(len(xs)):
        invariant(n == i)
        try:
            if xs[i] > 3:
                continue
            if xs[i] < 0:
                pass
        finally:
            n += 1
    return n
def ok_break(xs: list[int]) -> int:
    ensures(lambda r: 0 <= r <= 1)
    n = 0
    for x in xs:
        invariant(n == 0)
        try:
            break
        finally:
            n += 1
    return n
def bad_raises_other(n: int) -> int:
    raises(KeyError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    finally:
        if n < 0:
            raise KeyError("n")
def no_bare(n: int) -> int:
    raises(ValueError, n < 0)
    ensures(lambda r: r == n)
    try:
        return ok_root(n)
    finally:
        raise
def no_name(n: int) -> int:
    ensures(lambda r: r == n or r == 0)
    m = 0
    try:
        return ok_root(n)
    except ValueError as e:
        return 0
    finally:
        m = len(str(e))
def no_break(xs: list[int]) -> int:
    raises(ValueError, len(xs) > 0)
    ensures(lambda r: r == 0)
    for x in xs:
        try:
            raise ValueError("x")
        finally:
            break
    return 0
""") == []


CASES = """
def f(xs: list[int], d: dict[int, int], a: int, b: int) -> tuple[int, int]:
    modifies(xs)
    t = 0
    try:
        t = d[a]
        xs.append(t)
        try:
            t = xs[b] // a
        except IndexError as e:
            t = 100
            if a == 2:
                raise ValueError(f"{e}") from e
        else:
            t += d[b]
    except KeyError:
        t += 10
    except (ValueError, ZeroDivisionError):
        xs.pop()
        t += 20
    finally:
        xs.append(b)
        b = 100
    return t, len(xs)
"""


def test_real_runs() -> None:
    """What Python gives for some inputs is proved, and anything else is not."""
    import pyproven
    from pyproven.verify import check

    space: dict[str, object] = dict(vars(pyproven))
    exec(CASES, space)
    f = space["f"]
    for xs, d, a, b in itertools.product([[], [4]], [{0: 1}, {1: 5, 0: 2}, {2: 3}], [0, 1, 2], [0, 1]):
        r = f(list(xs), dict(d), a, b)  # type: ignore[operator]
        given = f"    requires(xs == {xs} and len(d) == {len(d)} and {' and '.join(f'{k} in d and d[{k}] == {v}' for k, v in d.items())} and a == {a} and b == {b})\n    modifies(xs)\n"
        given += "".join(f"    requires({k} not in d)\n" for k in (0, 1, 2) if k not in d)
        for claim, status in ((r, "verified"), ((r[0] + 1, r[1]), "not proved"), ((r[0], r[1] + 1), "not proved")):
            [got] = check(HEAD + CASES.replace("    modifies(xs)\n", given + f"    ensures(lambda r: r[0] == {claim[0]} and r[1] == {claim[1]})\n"))
            assert got.status == status, (xs, d, a, b, claim, got)


if __name__ == "__main__":
    pytest.main([__file__])
