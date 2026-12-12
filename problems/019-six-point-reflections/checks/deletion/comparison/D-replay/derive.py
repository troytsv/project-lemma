"""Independently derive the chart-D deletion lines from directed point pairs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
import json
from math import gcd, isqrt
from pathlib import Path
from time import process_time


HERE = Path(__file__).resolve().parent
FORMS = ((0, 0, 0), (0, 0, 1), (0, 0, 4), (1, 0, 0), (1, 0, 2), (0, 1, 0))


def primitive(vector):
    scale = gcd(*vector)
    if not scale:
        return vector
    if next(entry for entry in vector if entry) < 0:
        scale = -scale
    return tuple(entry // scale for entry in vector)


def labels(row, point):
    return sum(a * b for a, b in zip(row, point))


def directed_form(pair):
    a, b = pair
    return tuple(2 * i - j for i, j in zip(FORMS[a], FORMS[b]))


def deletion_lines(omit):
    inds = [i for i in range(6) if i != omit]
    raw = Counter()
    for q, s in combinations(permutations(inds, 2), 2):
        if len(set(q + s)) == 4:
            row = tuple(i - j for i, j in zip(directed_form(q), directed_form(s)))
            raw[row] += 1
    assert sum(raw.values()) == 60
    canonical = Counter()
    for row, count in raw.items():
        canonical[primitive(row)] += count
    return raw, canonical


def intersect(u, v):
    a, b, c = u
    d, e, f = v
    result = primitive((b * f - c * e, c * d - a * f, a * e - b * d))
    assert result[2]
    assert labels(u, result) == labels(v, result) == 0
    assert labels(u, (Fraction(result[0], result[2]), Fraction(result[1], result[2]), 1)) == 0
    assert labels(v, (Fraction(result[0], result[2]), Fraction(result[1], result[2]), 1)) == 0
    return result


def integer_labels(point):
    coords = tuple(labels(form, point) for form in FORMS)
    minimum = min(coords)
    return tuple(coord - minimum for coord in coords)


def prime_factors_at_least_29(value):
    value = abs(value)
    factors = set()
    if value == 0:
        return factors
    for candidate in range(2, isqrt(value) + 1):
        if value % candidate != 0:
            continue
        if candidate >= 29:
            factors.add(candidate)
        while value % candidate == 0:
            value //= candidate
        if candidate * candidate > value:
            break
    if value >= 29:
        factors.add(value)
    return factors


def active(raw, point, p=0):
    return sum(count for row, count in raw.items()
               if (labels(row, point) % p if p else labels(row, point)) == 0)


def physical(values, modulus=0):
    cast = lambda z: z % modulus if modulus else z
    points = tuple(map(cast, values))
    if len(set(points)) < 6:
        return None
    aset = set(points)
    if any(cast(2 * a - b) in aset for a, b in permutations(points, 2)):
        return None

    def score(actual):
        return len({cast(2 * a - b) for a in actual for b in actual})

    return score(points), tuple(score(points[:i] + points[i + 1:]) for i in range(6))


def reflection_exceptional_primes(values):
    outputs = sorted({2 * a - b for a in values for b in values})
    factors = set()
    for low, high in combinations(outputs, 2):
        factors |= prime_factors_at_least_29(high - low)
    return factors


def main():
    start = process_time()
    first_raw, first_counts = deletion_lines(5)
    second_raw, second_counts = deletion_lines(1)
    zero = (0, 0, 0)
    assert max(abs(gcd(*r)) for r in first_raw | second_raw) < 29
    assert all(b == 0 for _, b, _ in first_counts)
    assert max(abs(c) for a, b, c in first_raw | second_raw if not a and not b) < 29
    assert first_counts[zero] < 3
    first_all = sorted(r for r in first_counts if r[0])
    second = sorted(r for r in second_counts if r[1])

    # A zero-y crossing test after fixing x needs just the residuals a*x+c.
    # Any prime that changes either zero-y support divides one such nonzero residual.
    first = []
    residual_statistics = []
    for a, _, c in first_all:
        x = Fraction(-c, a)
        point = (x.numerator, 0, x.denominator)
        exceptional = set()
        second_horizontal = {r: n for r, n in second_raw.items() if r[1] == 0}
        for row in first_raw | second_horizontal:
            exceptional |= prime_factors_at_least_29(labels(row, point))
        first_supports = {p: active(first_raw, point, p) for p in [0, *sorted(exceptional)]}
        supports_where_first_holds = [p for p, n in first_supports.items() if n >= 3]
        if supports_where_first_holds:
            first.append((a, 0, c))
        for p in supports_where_first_holds:
            assert active(second_horizontal, point, p) < 3
        residual_statistics.append({
            "first_line": (a, 0, c), "first_supports": first_supports,
            "second_horizontal_supports": {p: active(second_horizontal, point, p)
                                            for p in [0, *sorted(exceptional)]},
            "eligible_characteristics": supports_where_first_holds,
        })

    points = {intersect(a, b) for a in first for b in second}
    shapes = {integer_labels(point) for point in points}
    assert all(0 < abs(point[-1]) < 29 for point in points)
    tested = Counter()
    low_score_controls = []
    characteristic_cases = Counter()
    minima = {}
    actual_intersections = []
    for point in sorted(points):
        shape = integer_labels(point)
        exceptional = sorted(reflection_exceptional_primes(shape))
        for p in [0, *exceptional]:
            tested[p] += 1
            outcome = physical(shape, p)
            if outcome is None:
                continue
            characteristic_cases[p] += 1
            score, deleted = outcome
            minima[p] = min(minima.get(p, score), score)
            assert score > 27 or min(deleted) < 22, (point, shape, p, outcome)
            if score <= 28 and min(deleted) >= 22:
                low_score_controls.append([point, shape, p, score, deleted])
        actual_intersections.append({"point": point, "translated_labels": shape, "exceptional_primes": exceptional})

    report = {
        "coordinate_order": "x,y,constant; first nonzero positive",
        "first_all": first_all, "first": first, "second": second,
        "lists": sorted(shapes), "intersections": actual_intersections,
        "omitted_5_all_rows": [[row, n] for row, n in sorted(first_counts.items())],
        "omitted_1_all_rows": [[row, n] for row, n in sorted(second_counts.items())],
        "support_by_first_line": residual_statistics,
        "physical_cases_checked_by_characteristic": tested,
        "progression_free_distinct_cases_by_characteristic": characteristic_cases,
        "minimum_AP_free_scores_by_characteristic": minima,
        "near_obstructions": low_score_controls,
        "cpu_seconds": round(process_time() - start, 5),
    }
    (HERE / "independent.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "first_count": len(first), "first_all_count": len(first_all), "second_count": len(second),
        "crossings": len(points), "translated_shapes": len(shapes), "physical_counts": tested,
        "ap_free_counts": characteristic_cases, "near_obstructions": low_score_controls,
        "cpu_seconds": report["cpu_seconds"],
    }, indent=2))


if __name__ == "__main__":
    main()
