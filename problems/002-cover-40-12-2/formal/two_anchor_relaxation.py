"""Positive controls for the two-anchor coordinate and excess constraints."""

from collections import Counter
from itertools import combinations
from random import Random
from time import process_time

# First nine rows of tenCore1 in PriceCertificate.lean.
CORE = tuple(map(frozenset, (
    (0, 1, 2, 3), (0, 4, 5, 6), (0, 7, 8, 9), (3, 4, 7, 10),
    (1, 5, 8, 10), (2, 5, 7, 11), (1, 4, 9, 11), (1, 6, 7, 12),
    (2, 4, 8, 12),
)))
LEFT = range(1, 4)
RIGHT = range(4, 7)
OUTSIDE = range(7, 15)


def fill(count, rng):
    low = [set(row) for row in CORE[:count] for _ in range(2)]
    available = {i: 12 - sum(i in row for row in low) for i in range(15)}
    ranks = [4] * (20 - 2 * count) + [5] * 20
    rows = [set() for _ in ranks]
    shared = available[0]
    for i in range(shared):
        rows[-1 - i].add(0)

    # Two shared high rows each spend one extra unit on both anchors.
    private_clients = list(range(len(rows) - shared)) + [len(rows) - 2, len(rows) - 1]
    for side in (LEFT, RIGHT):
        slots = [i for i in side for _ in range(available[i])]
        if len(slots) != len(private_clients):
            raise ValueError("private cell capacity mismatch")
        rng.shuffle(slots)
        for client, coord in zip(private_clients, slots):
            rows[client].add(coord)

    # Realize residual row degrees with the greatest available column degrees.
    order = list(range(len(rows)))
    rng.shuffle(order)
    order.sort(key=lambda i: ranks[i] - len(rows[i]), reverse=True)
    for i in order:
        cols = list(OUTSIDE)
        rng.shuffle(cols)
        cols.sort(key=available.__getitem__, reverse=True)
        for col in cols[: ranks[i] - len(rows[i])]:
            if available[col] <= 0:
                return None
            available[col] -= 1
            rows[i].add(col)
    return tuple(map(frozenset, low + rows))


def validate(rows, d):
    assert len(rows) == 40 and sum(len(row) == 4 for row in rows) == 20
    assert Counter(map(len, rows)) == {4: 20, 5: 20}
    assert [sum(i in row for row in rows) for i in range(15)] == [12] * 15
    low_types = Counter(row for row in rows if len(row) == 4)
    assert set(CORE[:d]) == {row for row, multiplicity in low_types.items() if multiplicity == 2}
    assert max(low_types.values()) == 2
    assert max(Counter(row for row in rows if len(row) == 5).values()) <= 5
    assert all(len(a & b) == 1 for a, b in combinations(CORE[:d], 2))
    for anchor in CORE[:2]:
        assert all(len(anchor & row) > 0 for row in rows)
        assert sum(len(anchor & row) - 1 for row in rows[4:]) == 2
    uncovered = sum(not (a & b) for a, b in combinations(rows, 2))
    assert uncovered > 0
    return uncovered


def main():
    start = process_time()
    for d in range(2, 10):
        rng = Random(d)
        for attempt in range(1, 257):
            rows = fill(d, rng)
            if rows is None or len(set(rows[2 * d : 20])) != 20 - 2 * d:
                continue
            if any(row in CORE[:d] for row in rows[2 * d : 20]):
                continue
            uncovered = validate(rows, d)
            masks = [sum(1 << i for i in row) for row in rows]
            print(f"d={d} attempt={attempt} uncovered={uncovered} masks={masks}")
            break
        else:
            raise ValueError(f"no positive control for d={d}")
    print(f"CPU {process_time() - start:.3f} s")


if __name__ == "__main__":
    main()
