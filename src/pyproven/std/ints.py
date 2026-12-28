"""Proved functions on whole numbers."""

from pyproven import decreases, ensures, invariant, requires


def clamp(n: int, low: int, high: int) -> int:
    """The number in the range that is closest to n."""
    requires(low <= high)
    ensures(lambda r: low <= r <= high and (r == n or (n < low and r == low) or (n > high and r == high)))
    return max(low, min(n, high))


def sign(n: int) -> int:
    """-1, 0 or 1."""
    ensures(lambda r: (n > 0 and r == 1) or (n == 0 and r == 0) or (n < 0 and r == -1))
    if n > 0:
        return 1
    return -1 if n < 0 else 0


def distance(a: int, b: int) -> int:
    """How far apart two numbers are."""
    ensures(lambda r: r >= 0 and (r == a - b or r == b - a))
    return abs(a - b)


def in_range(n: int, low: int, high: int) -> bool:
    """Whether n is at least low and less than high."""
    ensures(lambda r: r == (low <= n and n < high))
    return low <= n < high


def is_even(n: int) -> bool:
    ensures(lambda r: r == (n % 2 == 0))
    return n % 2 == 0


def divide_up(a: int, b: int) -> int:
    """a divided by b, rounded up: how many boxes of size b hold a things."""
    requires(b > 0)
    ensures(lambda r: (r - 1) * b < a and a <= r * b)
    return -(-a // b)


def round_down_to(n: int, step: int) -> int:
    """The largest multiple of step that is not above n."""
    requires(step > 0)
    ensures(lambda r: r <= n and n < r + step and r % step == 0)
    return n - n % step


def wrap(i: int, n: int) -> int:
    """A place in something of size n, going round at both ends."""
    requires(n > 0)
    ensures(lambda r: 0 <= r < n and (i < 0 or i >= n or r == i))
    return i % n


def square_root(n: int) -> int:
    """The square root, rounded down."""
    requires(n >= 0)
    ensures(lambda r: r >= 0 and r * r <= n and n < (r + 1) * (r + 1))
    r = 0
    while (r + 1) * (r + 1) <= n:
        invariant(r >= 0 and r * r <= n)
        decreases(n - r)
        r += 1
    return r


def sum_to(n: int) -> int:
    """0 + 1 + ... + n."""
    requires(n >= 0)
    ensures(lambda r: 2 * r == n * (n + 1))
    total = 0
    for i in range(n + 1):
        invariant(2 * total == i * (i - 1))
        total += i
    return total
