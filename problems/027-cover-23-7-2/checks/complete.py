"""The direct high-point recursion in the paper. No prices or solver."""
from fractions import Fraction


def complete(candidates, h, b):
    """Return a completion (or None) and the number of recursive calls, including this one."""
    if h == 0:
        return (None if any(b) else ()), 1
    if min(b) < 0 or max(b) > h:
        return None, 1
    full = sum(1 << j for j, t in enumerate(b) if not t)
    must = sum(1 << j for j, t in enumerate(b) if t == h)
    limit = sum(b) - 5 * (h - 1)
    live = [x for x in candidates if not x & full and x & must == must and x.bit_count() <= limit]
    if not live:
        return None, 1
    # A row using label j is compulsory when b[j] is positive.
    def priority(j):
        return Fraction(sum((x >> j) & 1 for x in live), b[j]), j
    pivot = 1 << min((j for j, t in enumerate(b) if t), key=priority)
    calls = 1
    for i, x in enumerate(live):
        if not x & pivot:
            continue
        # Choose the first type through the pivot used in the completion.
        # Keep x itself, since several points may have exactly the same type.
        rest = [y for k, y in enumerate(live) if y & x and (k >= i or not y & pivot)]
        demand = [t - ((x >> j) & 1) for j, t in enumerate(b)]
        tail, count = complete(rest, h - 1, demand)
        calls += count
        if tail is not None:
            return (x, *tail), calls
    return None, calls


def controls():
    # The only solution uses the first row twice.
    x, y = 0b11111, 0b111110000
    b = [2 * ((x >> j) & 1) + ((y >> j) & 1) for j in range(15)]
    rows, _ = complete([x, y], 3, b)
    if rows is None or sorted(rows) != [x, x, y]:
        raise ValueError("lost repeated high row")
    # Loads still match, but now the two points never meet.
    z = y << 1
    b = [(x >> j & 1) + (z >> j & 1) for j in range(15)]
    if complete([x, z], 2, b)[0] is not None:
        raise ValueError("missed disjoint high rows")
