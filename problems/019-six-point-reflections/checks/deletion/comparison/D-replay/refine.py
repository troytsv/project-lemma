"""Reconstruct the pruned certificate and check it against the supplied paired data."""

from collections import Counter, defaultdict
from itertools import product
import json
from math import isqrt
from time import process_time

from derive import FORMS, HERE, deletion_lines, directed_form, integer_labels, intersect, labels, physical


PAIRS = tuple(product(range(6), repeat=2))
REFLECTION_FORMS = tuple(map(directed_form, PAIRS))


def restriction(row, line):
    a, b, c = line
    x, y, k = row
    if a:
        return a * y - x * b, a * k - x * c
    return b * x, b * k - y * c


def forbidden_groups(line):
    groups = defaultdict(list)
    for code, form in enumerate(REFLECTION_FORMS):
        groups[restriction(form, line)].append(code)
    return [group for group in groups.values()
            if len(group) > 2 or (len(group) == 2 and len(set(PAIRS[group[0]] + PAIRS[group[1]])) < 4)]


def score(points, modulus=0):
    cast = lambda value: value % modulus if modulus else value
    return len({cast(2 * a - b) for a in points for b in points})


def profile(points, modulus):
    cast = lambda value: value % modulus if modulus else value
    residues = tuple(map(cast, points))
    all_points = set(residues)
    distinct = len(all_points) == 6
    progression_free = all(cast(2 * a - b) not in all_points for a in all_points for b in all_points if a != b)
    by_value = defaultdict(list)
    for centre, other in PAIRS:
        a, b = residues[centre], residues[other]
        by_value[cast(2 * a - b)].append({a, b})
    original = score(all_points, modulus)
    erased = tuple(score(all_points - {z}, modulus) for z in residues)
    assert original == len(by_value)
    assert erased == tuple(sum(any(z not in support for support in group) for group in by_value.values())
                           for z in residues)
    admissible = physical(points, modulus)
    assert admissible == ((original, erased) if distinct and progression_free else None)
    return distinct, progression_free, original, erased


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def main():
    start = process_time()
    _, first_counts = deletion_lines(5)
    _, second_counts = deletion_lines(1)
    first, second = [], []
    low_first, forbidden_first, forbidden_second = [], [], []
    for a, b, c in sorted(first_counts):
        if not a:
            continue
        assert b == 0
        line = (a, b, c)
        if conflicts := forbidden_groups(line):
            forbidden_first.append([line, conflicts])
            continue
        point = (-c, 0, a)
        values = tuple(labels(form, point) for form in FORMS[:5])
        if (integer_score := score(values)) < 22:
            low_first.append([line, values, integer_score])
            continue
        first.append(line)

    harmless_second = []
    for a, b, c in sorted(second_counts):
        line = (a, b, c)
        if not (a or b):
            harmless_second.append([line, second_counts[line]])
            continue
        if conflicts := forbidden_groups(line):
            forbidden_second.append([line, conflicts])
            continue
        assert b
        second.append(line)

    points = {intersect(f, g) for f, g in product(first, second)}
    shapes = {integer_labels(point) for point in points}
    assert all(0 < abs(point[-1]) < 29 for point in points)
    assert len(points) == len(shapes)
    bound = 3 * max(max(shape) for shape in shapes)
    test_moduli = [0] + [p for p in range(29, bound + 1) if prime(p)]

    # The derived sets above do not consult the comparison input.
    comparison_path = HERE.parent / "D" / "D.json"
    supplied = json.loads(comparison_path.read_bytes())
    comparison = {}
    for field, independent in [("first", first), ("second", second), ("lists", shapes)]:
        expected = set(map(tuple, supplied[field]))
        actual = set(independent)
        comparison[field] = {
            "supplied": len(expected), "independent": len(actual),
            "only_supplied": sorted(expected - actual), "only_independent": sorted(actual - expected),
        }
        assert expected == actual
    for (shift, scale, x, y), provided in zip(supplied["params"], supplied["lists"], strict=True):
        assert (x, y, scale) in points
        coords = tuple(labels(form, (x, y, scale)) for form in FORMS)
        assert shift == -min(coords), "incorrect common translation"
        assert tuple(shift + value for value in coords) == tuple(provided)
        assert coords[1] - coords[0] == scale and coords[4] - coords[3] == 2 * scale

    cases = Counter()
    near_obstructions = []
    full_profiles = []
    for point in sorted(points):
        values = integer_labels(point)
        outcomes = {}
        for p in test_moduli:
            distinct, ap_free, original, erased = profile(values, p)
            outcomes[p] = [distinct, ap_free, original, erased]
            if distinct and ap_free:
                cases[p] += 1
                assert original > 27 or min(erased) < 22
                if original == 28 and min(erased) >= 22:
                    near_obstructions.append([point, values, p, original, erased])
        full_profiles.append([point, values, outcomes])
    report = {
        "comparison": comparison,
        "first": first, "second": second, "lists": sorted(shapes),
        "first_low_score_exclusions": low_first,
        "first_forbidden_fibres": forbidden_first,
        "second_forbidden_fibres": forbidden_second,
        "second_constant_rows": harmless_second,
        "line_pair_count": len(first) * len(second),
        "distinct_intersections": len(points),
        "matched_supplied_params_and_shapes_in_paired_order": len(shapes),
        "uniform_reflection_span": bound,
        "tested_characteristics": test_moduli,
        "all_profile_counts": len(test_moduli) * len(shapes),
        "distinct_progression_free_counts": cases,
        "distinct_progression_free_profile_count": sum(cases.values()),
        "near_obstructions": near_obstructions,
        "cpu_seconds": round(process_time() - start, 5),
    }
    (HERE / "comparison.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    (HERE / "profiles.json").write_text(json.dumps(full_profiles, separators=(",", ":")) + "\n", encoding="utf-8")
    print(json.dumps({k: report[k] for k in (
        "comparison", "first_low_score_exclusions", "line_pair_count", "distinct_intersections",
        "matched_supplied_params_and_shapes_in_paired_order", "uniform_reflection_span",
        "all_profile_counts", "distinct_progression_free_profile_count", "near_obstructions", "cpu_seconds",
    )}, indent=2))


if __name__ == "__main__":
    main()
