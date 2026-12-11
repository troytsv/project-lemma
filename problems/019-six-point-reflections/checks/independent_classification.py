"""Independent endpoint tests using integer affine laws and direct coordinate enumeration."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import re
from time import perf_counter, process_time


def no_progression(points):
    return all(a + c != 2 * b for a, b, c in combinations(points, 3))


def reflected(points):
    return {a + a - b for a in points for b in points}


def primitive(points):
    shift = min(points)
    pts = tuple(sorted(a - shift for a in points))
    divisor = gcd(*pts)
    fwd = tuple(a // divisor for a in pts)
    rev = tuple(fwd[-1] - a for a in reversed(fwd))
    return min(fwd, rev)


def read_bases():
    source = Path(__file__).resolve().parents[1] / 'formal/FiveData.lean'
    text = source.read_text(encoding='utf-8')
    return [tuple(map(int, line.split(',')))
            for line in re.findall(r'\[([\s\d,]+)\]', text)
            if len(line.split(',')) == 5]


def crossing_scan(bases):
    counts = Counter()
    winners = set()
    fractional_controls = []
    for base in bases:
        assert len(set(base)) == len(base) == 5
        assert no_progression(base)
        intercepts = {
            -1: {2 * a for a in base},
            0: reflected(base),
            1: {0},
            2: {-a for a in base},
        }
        law_count = sum(map(len, intercepts.values()))
        assert law_count > 26
        needed = law_count - 26
        crossing_multiplicities = Counter(
            Fraction(c - b, p - q)
            for p, q in combinations(intercepts, 2)
            for b in intercepts[p]
            for c in intercepts[q]
        )
        for z, multiplicity in crossing_multiplicities.items():
            # Count pairs independently from the fibers of all evaluated laws.
            fibers = Counter(z.denominator * b + z.numerator * p
                             for p, values in intercepts.items() for b in values)
            assert sum(m * (m - 1) // 2 for m in fibers.values()) == multiplicity
            assert 6 % z.denominator == 0
            has_enough_pairs = multiplicity >= needed
            if has_enough_pairs:
                counts['high-multiplicity candidates'] += 1
            scaled = tuple(sorted((*[z.denominator * a for a in base], z.numerator)))
            counts['crossings'] += 1
            if len(set(scaled)) != 6:
                counts['repeated point'] += 1
                continue
            if not no_progression(scaled):
                counts['progression'] += 1
                continue
            size = len(reflected(scaled))
            counts['eligible'] += 1
            if z.denominator > 1:
                counts['fractional eligible'] += 1
                fractional_controls.append((size, z, base))
            assert size >= 26, (base, z, scaled, size)
            if size == 26:
                assert has_enough_pairs, (base, z, multiplicity, needed)
                counts['ties'] += 1
                counts['high-multiplicity ties'] += 1
                winners.add(primitive(scaled))
    return counts, winners, min(fractional_controls)


def direct_scan(maximum):
    counts = Counter()
    winners = set()
    for tail in combinations(range(1, maximum + 1), 5):
        pts = (0, *tail)
        counts['inputs'] += 1
        if not no_progression(pts):
            continue
        counts['eligible'] += 1
        size = len(reflected(pts))
        assert size >= 26, (pts, size)
        if size == 26:
            counts['ties'] += 1
            winners.add(primitive(pts))
    return counts, winners


def direct_five_catalogue(maximum):
    catalogue = set()
    for tail in combinations(range(1, maximum + 1), 4):
        points = (0, *tail)
        if gcd(*tail) == 1 and no_progression(points) and len(reflected(points)) <= 21:
            catalogue.add(points)
    return catalogue


def rank_five_catalogue():
    """Exhaust all directions by fraction-free row elimination, with no diameter cutoff."""
    coordinate_rows = [tuple(int(i < j) for i in range(4)) for j in range(5)]
    identity = [tuple(int(i == j) for i in range(4)) for j in range(4)]

    def lin(a, b, p, q):
        return tuple(p * x + q * y for x, y in zip(a, b))

    def pivot(row):
        return next(i for i, x in enumerate(row) if x)

    def quotient(row, echelon):
        for basis_row in echelon:
            i = pivot(basis_row)
            row = lin(row, basis_row, basis_row[i], -row[i])
        return row

    def append(echelon, row):
        residual = quotient(row, echelon)
        if any(residual):
            return sorted([*echelon, residual], key=pivot)

    def one_sign(row):
        return any(row) and (min(row) >= 0 or max(row) <= 0)

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    off = [lin(a, b, 2, -1) for a in coordinate_rows for b in coordinate_rows if a != b]
    prog = [lin(lin(a, b, 1, -2), c, 1, 1) for a, b, c in combinations(coordinate_rows, 3)]
    raw_collisions = {lin(a, b, 1, -1) for a, b in combinations(off, 2)}
    assert all(any(row) for row in raw_collisions)
    collisions = sorted(row for row in raw_collisions if not one_sign(row))
    assert len(collisions) == 45
    assert min(len({quotient(x, [r]) for x in off}) for r in collisions) >= 17

    counts = Counter()
    for a, b in combinations(collisions, 2):
        counts['rank-two row pairs'] += 1
        echelon = append([a], b)
        assert echelon is not None
        if len({quotient(x, echelon) for x in off}) >= 17:
            continue
        # Exclude a physical two-row span with a one-sign or progression vector.
        assert any(not any(quotient(row, echelon)) for row in prog) or any(
            one_sign(lin(a, b, b[i], -a[i])) for i in range(4))
        counts['excluded deficient two-row pairs'] += 1

    bases = set()
    for a, b, c in combinations(collisions, 3):
        counts['row triples'] += 1
        echelon = append(append([a], b), c)
        if echelon is None:
            continue
        (free,) = set(range(4)) - {pivot(row) for row in echelon}
        gaps = tuple(quotient(unit, echelon)[free] for unit in identity)
        assert all(dot(row, gaps) == 0 for row in (a, b, c))
        if max(gaps) < 0:
            gaps = tuple(-x for x in gaps)
        if min(gaps) <= 0 or any(dot(row, gaps) == 0 for row in prog):
            continue
        if len({dot(row, gaps) for row in off}) > 16:
            continue
        d = gcd(*gaps)
        pts = [0]
        for gap in gaps:
            pts.append(pts[-1] + gap // d)
        bases.add(tuple(pts))
    return bases, counts


def main():
    wall, cpu = perf_counter(), process_time()
    expected = {(0, 1, 3, 7, 9, 12), (0, 1, 4, 6, 9, 10),
                (0, 2, 3, 7, 8, 10), (0, 2, 5, 6, 9, 11)}
    bases = read_bases()
    assert len(bases) == len(set(bases)) == 144
    assert max(base[-1] for base in bases) == 24
    assert direct_five_catalogue(28) == set(bases)
    print('Direct primitive five-point catalogue through diameter 28:', len(bases))
    rank_bases, counts = rank_five_catalogue()
    assert rank_bases == set(bases)
    print('Unbounded five-point catalogue by row elimination:', len(rank_bases), counts)
    counts, winners, fractional = crossing_scan(bases)
    assert winners == expected
    assert counts['high-multiplicity candidates'] == 1518
    assert counts['high-multiplicity ties'] == counts['ties'] == 20
    print('Crossing sweep:', counts)
    print('Smallest fractional control:', fractional)
    print('Crossing classes:', sorted(winners))
    counts, winners = direct_scan(40)
    assert winners == expected
    print('Direct diameter-40 sweep:', counts)
    print('Direct classes:', sorted(winners))
    for pts in sorted(expected):
        deletion_cards = [len(reflected(pts[:i] + pts[i + 1:])) for i in range(6)]
        moved = tuple(sorted(10**18 - 997 * x for x in pts))
        assert primitive(moved) == pts
        assert no_progression(moved) and len(reflected(moved)) == 26
        print('Deletion cards', pts, deletion_cards)
    print(f'wall {perf_counter() - wall:.3f}s; CPU {process_time() - cpu:.3f}s')


if __name__ == '__main__':
    main()
