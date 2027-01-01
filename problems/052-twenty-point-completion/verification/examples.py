"""Reconstruct the twenty-point examples from the table, with labels 1 to 20."""
from itertools import combinations
from math import comb


GROUPS = range(1, 6)
POINTS = set(range(1, 21))
FIRST = (1, 2, 3)
ODD = ("001", "010", "100", "111")
EVEN = ("000", "011", "101", "110")


def check(condition, label):
    if not condition:
        raise ValueError(label)


def block(support, bits):
    """Read one bit per group in increasing order of the three group names."""
    points = set()
    for group, bit in zip(support, bits):
        a, b, c, d = (g for g in GROUPS if g != group)
        pair = set(support) - {group}
        if pair in ({a, b}, {c, d}):
            halves = ((1, 2), (3, 4))
        elif pair in ({a, c}, {b, d}):
            halves = ((1, 3), (2, 4))
        else:
            halves = ((1, 4), (2, 3))
        points.update(4 * (group - 1) + i for i in halves[int(bit)])
    return frozenset(points)


def packing(rows):
    if not all(len(row) == 6 and row <= POINTS for row in rows):
        return False
    triples = [t for row in rows for t in combinations(sorted(row), 3)]
    return len(triples) == len(set(triples))


def degrees(rows):
    return [sum(p in row for row in rows) for p in sorted(POINTS)]


def main():
    supports = list(combinations(GROUPS, 3))
    common = {block(s, bits) for s in supports if s != FIRST for bits in ODD}
    first = {bits: block(FIRST, bits) for bits in ODD + EVEN}
    plain = common | {first[bits] for bits in ODD}
    mixed = common | {first[bits] for bits in EVEN}
    check(block((1, 3, 5), "100") == {2, 4, 9, 12, 17, 19}, "group order")
    check(len(plain) == len(mixed) == 40 and packing(plain) and packing(mixed),
          "two packings")
    check(plain & mixed == common and len(common) == 36, "common blocks")
    print("40 blocks in each packing with", len(common), "in common")

    # Thirteen blocks through a point would leave thirteen five-sets on
    # nineteen points. Balancing their 65 visits minimizes the meeting count.
    # Each pair can meet at most once, since it already shares the fixed point.
    q, r = divmod(13 * 5, 19)
    meetings = (19 - r) * comb(q, 2) + r * comb(q + 1, 2)
    check(meetings > comb(13, 2), "point bound")
    base = common | {first["111"]}
    blocked = base | {first["000"]}
    check(len(blocked) == 38 and packing(blocked), "blocked packing")
    check(degrees(blocked) == [11] * 12 + [12] * 8, "saturated points")
    check(first["000"] | first["111"] == set(range(1, 13)), "two covering blocks")
    print("38 blocked. Points 13 to 20 are full. Blocks 000 and 111 allow only 2 + 2 = 4.")

    good = base | {first["001"]}
    check(len(good) == 38 and packing(good), "extendible packing")
    check(plain - good == {first["010"], first["100"]}, "deleted blocks")
    near = good | {first["010"]}
    check(len(near) == 39 and packing(near), "first addition")
    counts = degrees(near)
    check(sorted(counts) == [11] * 6 + [12] * 14, "degree profile")
    missing = frozenset(p for p, n in enumerate(counts, 1) if n == 11)
    check(missing == first["100"] == {3, 4, 5, 6, 9, 10}, "degree eleven")
    check(near | {missing} == plain, "recovery")
    print("38 extendible. Restore 010 and then 100 on groups 1, 2, 3.")
    print("39 blocks. Points of degree eleven", *sorted(missing))

    for old, kept, expected in (("001", "010", {1, 2, 9, 10}),
                                ("111", "100", {5, 6, 9, 10})):
        changed = (plain - {first[old]}) | {first["000"]}
        overlap = first["000"] & first[kept]
        check(len(changed) == 40 and first[kept] in changed and not packing(changed),
              "single change")
        check(overlap == expected, "four repeated points")
        print(old, "to 000 clashes with", kept, "on", *sorted(overlap))

    # A relabelling would give five points meeting every mixed block evenly.
    # The six chosen blocks count every point oddly, ruling this out.
    origins = {1, 5, 9, 13, 17}
    check(sorted(len(row & origins) for row in plain) == [0] * 10 + [2] * 30,
          "even intersections")
    chosen = {block(s, "000" if s == FIRST else "100") for s in supports if 1 in s}
    check(len(chosen) == 6 and chosen <= mixed, "six mixed blocks")
    visits = degrees(chosen)
    check(visits == [1, 5, 3, 3] + [3, 1, 1, 1] * 4, "all twenty counts odd")
    print("Plain. Every block meets these points evenly", *sorted(origins))
    print("Mixed. Point counts in the six blocks", *visits)


if __name__ == "__main__":
    main()
