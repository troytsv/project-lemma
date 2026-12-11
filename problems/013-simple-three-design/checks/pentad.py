"""Check the integer square bound directly on physical subsets of the exterior."""
from collections import Counter
from itertools import combinations
from time import process_time


MARKED_PAIRS = (3, 12, 48)
POINTS = tuple(1 << i for i in range(11))


def square_floor(total, count):
    """Minimum sum of squares of count integers with given sum."""
    q, r = divmod(total, count)
    return (count - r) * q**2 + r * (q + 1)**2


def containing(blocks, target):
    return sum(mask & target == target for mask in blocks)


def find_conflict(rows):
    zero = [
        sum(point for point, holes in zip(POINTS, rows) if not holes & (1 << j))
        for j in range(7)
    ]
    known = zero + list(MARKED_PAIRS)
    pairs = [p | q for p, q in combinations(POINTS, 2)]
    both = {pair: 14 - containing(known, pair) for pair in pairs}
    layer3 = {
        pair: 2 * containing(zero, pair) - 3 - 3 * (pair in MARKED_PAIRS)
        for pair in pairs
    }
    triples = [p | q | r for p, q, r in combinations(POINTS, 3)]
    remaining = {triple: 5 - containing(zero, triple) for triple in triples}

    for size in (2, 4):
        for i, p in enumerate(POINTS):
            marked = i < 6
            others = [q for q in POINTS if q != p]
            for subset in combinations(others, size):
                total = sum(both[p | q] for q in subset)
                total3 = sum(layer3[p | q] for q in subset)
                square = total + 2 * sum(
                    remaining[p | q | r] for q, r in combinations(subset, 2)
                )
                lower = square_floor(total - total3, 20 + 5 * marked)
                lower += square_floor(total3, 10 - 5 * marked)
                if square < lower:
                    return i, tuple(q.bit_length() - 1 for q in subset), square, lower
    return None


def sorted_layouts():
    """Sort columns by marked rows, then sort the five unmarked row masks."""
    masks = {s: tuple(x for x in range(128) if x.bit_count() == s) for s in (2, 3)}

    def visit(rows, signatures):
        i = len(rows)
        if i == 11:
            assert all(column.bit_count() == 4 for column in signatures)
            yield rows
            return
        for new in masks[3 if i < 6 else 2]:
            if i < 6:
                if any(
                    (new & old).bit_count() < (2 if j // 2 == i // 2 else 1)
                    for j, old in enumerate(rows)
                ):
                    continue
                # Only tied columns can become out of order on this marked row.
                if any(
                    left == right and (new >> j & 1) > (new >> (j + 1) & 1)
                    for j, (left, right) in enumerate(zip(signatures, signatures[1:]))
                ):
                    continue
            elif i > 6 and new < rows[-1]:
                continue
            extended = tuple((col << 1) + (new >> j & 1) for j, col in enumerate(signatures))
            if any(not 4 - (10 - i) <= col.bit_count() <= 4 for col in extended):
                continue
            if any((a & b).bit_count() > 2 for a, b in combinations(extended, 2)):
                continue
            yield from visit(rows + (new,), extended)

    yield from visit((), (0,) * 7)


def main():
    started = process_time()
    # Independently computed worked layout. Columns are sets of omitted points.
    control = [7, 7, 25, 26, 44, 52, 33, 66, 72, 80, 96]
    assert find_conflict(control) == (10, (0, 1, 2, 3), 102, 104)
    counts = Counter()
    for layout in sorted_layouts():
        witness = find_conflict(layout)
        assert witness is not None, layout
        counts[len(witness[1])] += 1
    assert counts == {2: 1011, 4: 177}, counts
    print("All 1,188 sorted layouts rejected:", dict(counts))

    # Consecutive integers attain equality, so a strict lower bound would fail.
    for q in range(5):
        for n in range(1, 11):
            for r in range(n):
                values = [q] * (n - r) + [q + 1] * r
                assert sum(x * x for x in values) == square_floor(sum(values), n)
    print("Consecutive-value controls passed. CPU seconds:", process_time() - started)


if __name__ == "__main__":
    main()
