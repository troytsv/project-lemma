"""Enumerate the layouts and verify both direct completions and integer prices."""
import json
from itertools import combinations
from pathlib import Path
from time import process_time
from rows import layers
import complete


def require(ok, why):
    if not ok:
        raise ValueError(why)


def check_low(M, f):
    require(len(M) == 15 and all(type(x) is int and 0 <= x < 1 << f for x in M), 'layout')
    low = [frozenset(j for j, m in enumerate(M) if m >> i & 1) for i in range(f)]
    require(all(len(r) == 4 for r in low), 'low row size')
    require(all(a & b for a, b in combinations(low, 2)), 'low row pair')
    require(len(set(low)) == f, 'duplicate low')
    b = [7 - sum(j in r for r in low) for j in range(15)]
    require(min(b) >= 0, 'overfull label')
    # Each of the 23-f further points must use at least one slot on each row.
    room = [sum(b[j] for j in r) - (23 - f) for r in low]
    require(all(0 <= x <= 2 for x in room), 'low excess')
    return low, b, room


def options(M, f):
    low, b, room = check_low(M, f)
    U = [i for i, x in enumerate(b) if x]
    masks = [(sum(1 << j for j in r), 1 + e) for r, e in zip(low, room)]
    P = set()
    for size in range(5, f - 5 + 1):
        for p in combinations(U, size):
            a = sum(1 << i for i in p)
            if all(1 <= (a & r).bit_count() <= limit for r, limit in masks):
                P.add(frozenset(p))
    return b, P


def separate(v, h, b, P):
    require(len(v) == 16 and all(type(a) is int for a in v), 'invalid coefficients')
    require(h * v[0] + sum(x * y for x, y in zip(v[1:], b)) > 0, 'nonpositive demand')
    for p in P:
        require(v[0] + sum(v[j + 1] for j in p) <= 0, 'positive candidate')


def verify_case(f, M, steps, final):
    b, P = options(M, f)
    h = 23 - f
    count = len(P)
    for items, v in steps:
        require(all(type(i) is int for i in items), 'point label')
        x = frozenset(items)
        require(len(x) == len(items) and x in P, 'removed candidate unavailable')
        # Assume one copy. The others must meet it. Further copies remain possible.
        separate(v, h - 1, [a - (i in x) for i, a in enumerate(b)], (p for p in P if p & x))
        P.remove(x)
    separate(final, h, b, P)
    return count


def verify(direct_only):
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    complete.controls()
    widths = [1, 1, 3, 11, 36, 141, 472, 1169, 1683, 1219, 459, 93, 15, 1, 0]
    cases = None if direct_only else [
        json.loads(line) for line in Path(__file__).with_name('prices.jsonl').read_text().splitlines()
    ]
    totals = {10: (4975, 35318), 11: (1910, 7507), 12: (1662, 3698), 13: (1638, 703)}
    t = process_time()
    index = 0
    removals = []
    for f, T in layers():
        require(len(T) == widths[f], "unexpected number of layouts")
        if f < 10:
            continue
        if f == 14:
            require(index == 568 and not T, "unclosed frontier")
            if cases is not None:
                require(len(cases) == index and removals == [(3, 2), (36, 6), (68, 10), (471, 2)], "certificate inventory")
                print("Checked every price. Conditional steps", removals)
            print(f"Excluded all {index} layouts in {process_time()-t:.3f} CPU seconds.")
            return
        total = calls = 0
        for M in T:
            b, P = options(M, f)
            masks = sorted(sum(1 << i for i in p) for p in P)
            ans, visited = complete.complete(masks, 23 - f, b)
            require(ans is None, f"completion in layout {index}: {ans}")
            total += len(P)
            calls += visited
            if cases is not None:
                n, key, steps, v = cases[index]
                require(n == f and key == list(M), 'certificate for wrong layout')
                verify_case(f, M, steps, v)
                if steps:
                    removals.append((index, len(steps)))
            index += 1
        require((total, calls) == totals[f], "candidate count or direct recursion changed")
        print(f"  {f} lows, {total} candidates, {calls} calls", flush=True)
    raise ValueError('low-row frontier has not closed')


if __name__ == '__main__':
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--direct', action='store_true', help='use only the elementary recursion, without the price file')
    verify(p.parse_args().direct)
