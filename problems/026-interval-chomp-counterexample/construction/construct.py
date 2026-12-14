"""Construct the ten candidate automata from width 45 and width 43."""
from functools import cache
import gc
import gzip
import hashlib
import json
from pathlib import Path
from time import process_time


def mask(offsets):
    return sum(1 << d for d in offsets)


def boundaries(a, record):
    """For each first absent playable x, compute the losing sets above x."""
    gaps = tuple(range(1, a)) + tuple(range(2*a - 5, 2*a))

    def positive(d):
        return a <= d <= 2*a - 6 or d >= 2*a

    # Binary decision nodes (offset from x, absent branch, present branch).
    # Nodes 0 and 1 are false and true, beyond the last possible offset.
    nodes = [(2*a, 0, 0), (2*a, 1, 1)]
    unique = {}

    def make(i, low, high):
        if low == high:
            return low
        key = i, low, high
        if key not in unique:
            unique[key] = len(nodes)
            nodes.append(key)
        return unique[key]

    def branches(u, j):
        i, low, high = nodes[u]
        assert i >= j
        return (low, high) if i == j else (u, u)

    @cache
    def union(u, v):
        if u == v or v == 0 or u == 1:
            return u
        if u == 0 or v == 1:
            return v
        i, low, high = nodes[u]
        j, left, right = nodes[v]
        if i == j:
            return make(i, union(low, left), union(high, right))
        if i < j:
            return make(i, union(low, v), union(high, v))
        return make(j, union(u, left), union(u, right))

    @cache
    def clear(u, deleted):
        i, low, high = nodes[u]
        if not deleted >> i:
            return u
        if (deleted >> i) & 1:
            return clear(low, deleted)
        return make(i, clear(low, deleted), clear(high, deleted))

    @cache
    def shift(u):
        if u < 2:
            return u
        i, low, high = nodes[u]
        assert i > 0
        return make(i - 1, shift(low), shift(high))

    @cache
    def invalid(offsets):
        # A surviving successor cannot have an absent predecessor.
        bad = 0
        for i in offsets:
            successor = 0
            for j in reversed(offsets):
                if positive(j - i):
                    successor = make(j, successor, 1)
            bad = union(bad, make(i, successor, 0))
        return bad

    @cache
    def solve(offsets, excluded):
        if excluded == 1:
            return 0
        if not offsets:
            assert excluded == 0
            return 1
        i, tail = offsets[0], offsets[1:]
        absent, present = branches(excluded, i)
        low = solve(tail, absent)
        # Playing i removes i and its successors. If that child loses,
        # exclude this assignment from the losing parents with i present.
        move_wins = clear(low, mask(j for j in tail if positive(j - i)))
        return make(i, low, solve(tail, union(present, move_wins)))

    earlier = ()
    for x in range(a, 11*a):
        if not positive(x):
            earlier = tuple(shift(u) for u in earlier)
            continue
        offsets = tuple(d for d in gaps if positive(x + d))
        forced_absent = ((1 << (2*a)) - 1) ^ mask(offsets)
        excluded = invalid(offsets)
        for u in earlier:
            excluded = union(excluded, clear(u, forced_absent))
        losing = solve(offsets, excluded)
        record(x, offsets, nodes, losing)

        # All optional places survive just after opening at x.
        u = losing
        while u >= 2:
            u = nodes[u][2]
        if u == 1:
            return x

        # At a later first hole x is present before the next move.
        prior = [branches(u, 0)[1] for u in earlier]
        earlier = tuple(sorted({shift(u) for u in prior + [losing] if u}))

        # Reclaim diagrams that are no longer reachable from earlier moves.
        if len(nodes) > 180000:
            for fn in (solve, union, shift, clear, invalid):
                fn.cache_clear()
            old, nodes = nodes, nodes[:2]
            unique.clear()

            @cache
            def copy(u):
                if u < 2:
                    return u
                i, low, high = old[u]
                return make(i, copy(low), copy(high))

            earlier = tuple(sorted(copy(u) for u in earlier))
            copy.cache_clear()
            old = None
        if sum(fn.cache_info().currsize for fn in (solve, union, shift, clear)) > 300000:
            for fn in (solve, union, shift, clear):
                fn.cache_clear()
    raise ValueError(f"no winning opening found at width {a}")


def diagrams(a):
    """Change variables from optional places to relative column heights."""
    levels = {}

    def record(x, offsets, nodes, losing):
        k, r = divmod(x, a)
        lookup, tree, root = levels.setdefault(k, ({}, [None, None], 0))

        def make(children):
            if not any(children):
                return 0
            if children not in lookup:
                lookup[children] = len(tree)
                tree.append(children)
            return lookup[children]

        @cache
        def union(u, v):
            if not u or u == v:
                return v
            if not v:
                return u
            assert u > 1 and v > 1
            return make(tuple(union(m, n) for m, n in zip(tree[u], tree[v])))

        choices = []
        for j in range(a):
            # Before column r, row k is already filled. A row-one gap
            # also contributes one placeholder at the bottom of its column.
            fixed = int(j < r) + int(k == 1 and j >= a - 5)
            places = [d for d in offsets if (r + d) % a == j]
            row = []
            for letter in range(4):
                count = letter - fixed
                if 0 <= count <= len(places):
                    row.append((mask(places), mask(places[:count])))
                else:
                    row.append(None)
            choices.append(row)

        # Columns can fix binary variables out of order. Keep the residual
        # functions as local nodes with negative indices.
        local = []
        index = {}

        @cache
        def restrict(u, assigned, bits):
            if u in (0, 1):
                return u
            d, low, high = nodes[u] if u >= 0 else local[-u - 1]
            if not assigned >> d:
                return u
            if (assigned >> d) & 1:
                return restrict(high if (bits >> d) & 1 else low, assigned, bits)
            low, high = restrict(low, assigned, bits), restrict(high, assigned, bits)
            if low == high:
                return low
            key = d, low, high
            if key not in index:
                local.append(key)
                index[key] = -len(local)
            return index[key]

        @cache
        def build(j, u):
            if not u:
                return 0
            if j == a:
                assert u == 1
                return 1
            return make(tuple(0 if c is None else build(j + 1, restrict(u, *c))
                              for c in choices[j]))

        levels[k] = lookup, tree, union(root, build(0, losing))
        for fn in (restrict, build, union):
            fn.cache_clear()

    opening = boundaries(a, record)
    assert opening == 11*a - 8 and set(levels) == set(range(1, 11))
    for k in range(1, 11):
        _, tree, root = levels[k]
        layer = [0, root]
        tables = []
        for _ in range(a):
            # Number states in order of first use, with 0 reserved for rejection.
            nxt = {0: 0}
            rows = []
            for u in layer:
                children = tree[u] if u else (0, 0, 0, 0)
                rows.append(tuple(nxt.setdefault(v, len(nxt)) for v in children))
            layer = list(nxt)
            tables.append(rows)
        assert layer == [0, 1]
        yield tables


def align(short, long):
    """Map long-stage 17 to short-stage 15 by matching suffix functions."""
    assert len(short) == 43 and len(long) == 45 and short[:17] == long[:17]
    left = right = [0, 1]
    for j in range(42, 14, -1):
        small = [tuple(left[v] for v in row) for row in short[j]]
        large = [tuple(right[v] for v in row) for row in long[j + 2]]
        ids = {row: i for i, row in enumerate(small)}
        assert len(ids) == len(small) == len(large) and set(small) == set(large)
        left = list(range(len(ids)))
        right = [ids[row] for row in large]
    return right


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled, without -O or -OO.")
    start = process_time()
    wide = list(diagrams(45))
    gc.collect()
    print("Constructed width 45", flush=True)
    lines = []
    for short, long in zip(diagrams(43), wide, strict=True):
        rename = align(short, long)
        # Keep 15 prefix stages, one repeatable pair and the last 24 stages.
        stages = long[:17] + long[21:]
        stages[16] = [[rename[v] for v in row] for row in long[16]]
        lines.append(json.dumps(stages, separators=(",", ":")) + "\n")
    print("Constructed width 43 and aligned all ten pairs of diagrams", flush=True)
    generated = "".join(lines).encode("ascii")
    expected = Path(__file__).resolve().parents[1] / "checks" / "certificate.gz"
    if generated != gzip.decompress(expected.read_bytes()):
        raise ValueError("constructed bytes differ from the decompressed certificate")
    print(f"Matched all {len(generated)} bytes, SHA-256 {hashlib.sha256(generated).hexdigest()}")
    print(f"CPU seconds {process_time() - start:.3f}")


if __name__ == "__main__":
    main()
