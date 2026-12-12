"""Independent literal chart-certificate checker for one selected input."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
import json
from math import gcd, isqrt
from pathlib import Path
from time import process_time


HERE = Path(__file__).resolve().parent
PAIRS = tuple(product(range(6), repeat=2))
DIAGONAL = tuple(7 * i for i in range(6))


def sign_primitive(values):
    scale = gcd(*values)
    if scale == 0:
        return values
    if next(value for value in values if value) < 0:
        scale = -scale
    return tuple(value // scale for value in values)


def difference(u, v):
    return tuple(a - b for a, b in zip(u, v))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def reflection_forms(coords):
    return tuple(tuple(2 * a - b for a, b in zip(coords[i], coords[j])) for i, j in PAIRS)


def retained_codes(omitted, skipped):
    return tuple(k for k, (i, j) in enumerate(PAIRS) if omitted not in (i, j) and k not in skipped)


def restrict(form, line):
    a, b, c = line
    x, y, k = form
    if a:
        return a * y - b * x, a * k - c * x
    assert b
    return b * x, b * k - c * y


def groups_on_line(forms, line):
    groups = defaultdict(list)
    for k, form in enumerate(forms):
        groups[restrict(form, line)].append(k)
    return tuple(groups.values())


def explain_impossible_line(forms, line):
    groups = groups_on_line(forms, line)
    for group in groups:
        if len(group) >= 3:
            return "forced_triple", group[:3]
        if len(group) == 2 and len(set(PAIRS[group[0]] + PAIRS[group[1]])) < 4:
            return "forced_overlap", group
    for omit in range(6):
        all_retained_codes = set(retained_codes(omit, ()))
        forced_score_bound = sum(any(k in all_retained_codes for k in group) for group in groups)
        if forced_score_bound < 22:
            return "low_deletion_score", (omit, forced_score_bound)
    if len(groups) < 27:
        return "low_original_score", len(groups)
    return None


def cross(first, second):
    a, b, c = first
    x, y, k = second
    return b * k - c * y, c * x - a * k, a * y - b * x


def int_coordinates(coords, point):
    values = tuple(dot(row, point) for row in coords)
    lo = min(values)
    return -lo, tuple(x - lo for x in values)


@cache
def prime_factors_at_least_29(value):
    assert value >= 0
    if value < 29:
        return ()
    factors = []
    for d in range(2, isqrt(value) + 1):
        if value % d == 0:
            if d >= 29:
                factors.append(d)
            while value % d == 0:
                value //= d
        if d * d > value:
            break
    if value >= 29:
        factors.append(value)
    return tuple(factors)


def exceptional_primes(values):
    outputs = sorted({2 * a - b for a in values for b in values})
    return sorted({p for a, b in combinations(outputs, 2) for p in prime_factors_at_least_29(b - a)})


def physical(values, p):
    cast = (lambda n: n % p) if p else (lambda n: n)
    labels = tuple(map(cast, values))
    aset = set(labels)

    def score(points):
        return len({cast(2 * a - b) for a in points for b in points})

    original = score(aset)
    deletions = tuple(score(aset - {z}) for z in labels)
    distinct = len(aset) == 6
    ap_free = all(cast(2 * a - b) not in aset for a in aset for b in aset if a != b)

    fibres = defaultdict(set)
    for a, b in product(aset, repeat=2):
        fibres[cast(a + a - b)].add((a, b))
    assert original == len(fibres)
    assert deletions == tuple(sum(any(z not in (a, b) for a, b in group)
                                  for group in fibres.values()) for z in labels)
    off = {r: {pair for pair in group if pair[0] != pair[1]} for r, group in fibres.items()}
    off = {value: group for value, group in off.items() if group}
    fibre_sizes = Counter(map(len, off.values()))
    all_doubles_disjoint = all(set(q).isdisjoint(s) for group in off.values() if len(group) == 2
                               for q, s in combinations(group, 2))
    deletion_doubles = tuple(sum(sum(z not in pair for pair in group) == 2
                                 for group in off.values()) for z in labels)

    # Alternate route: form the physical ordered pairs after the removal itself.
    def count_double_after(z):
        deletion = aset - {z}
        counts = Counter(cast(2 * a - b) for a in deletion for b in deletion if a != b)
        return sum(n == 2 for n in counts.values())

    assert deletion_doubles == tuple(map(count_double_after, labels))
    labelled = tuple(cast(2 * labels[i] - labels[j]) for i, j in PAIRS)
    triple_or_more = any(n >= 3 for n in Counter(labelled).values())
    forbidden_overlap = any(labelled[i] == labelled[j] and len(set(PAIRS[i] + PAIRS[j])) < 4
                            for i, j in combinations(range(36), 2)) if distinct else None
    if distinct:
        assert triple_or_more == any(len(group) >= 3 for group in fibres.values())
        assert forbidden_overlap == any(len(set(q + s)) < 4 for group in fibres.values()
                                        for q, s in combinations(group, 2))
        if ap_free:
            assert triple_or_more == any(size >= 3 for size in fibre_sizes)
            if not triple_or_more:
                assert forbidden_overlap == (not all_doubles_disjoint)
    return {
        "distinct": distinct, "ap_free": ap_free, "original": original, "deletions": deletions,
        "off_fibres": dict(sorted(fibre_sizes.items())), "double_supports_disjoint": all_doubles_disjoint,
        "deletion_doubles": deletion_doubles, "triple_or_more": triple_or_more,
        "forbidden_overlap": forbidden_overlap,
    }


def code_deletion_checks(values, p, cuts, profile):
    if not profile["distinct"]:
        return None
    cast = (lambda n: n % p) if p else (lambda n: n)
    labels = tuple(map(cast, values))
    original = defaultdict(set)
    for k, (a, b) in enumerate(PAIRS):
        original[cast(labels[a] + labels[a] - labels[b])].add(k)
    results = []
    for cut in cuts:
        omitted = cut["v"]
        erased_codes = set(retained_codes(omitted, ()))
        kept_codes = set(retained_codes(omitted, cut["skip"]))
        erased_word = {value: group & erased_codes for value, group in original.items() if group & erased_codes}
        kept_word = {value: group & kept_codes for value, group in original.items() if group & kept_codes}
        direct = defaultdict(set)
        direct_kept = defaultdict(set)
        for a in range(6):
            if a == omitted:
                continue
            for b in range(6):
                if b != omitted:
                    k = 6 * a + b
                    value = cast(2 * labels[a] - labels[b])
                    direct[value].add(k)
                    if k not in cut["skip"]:
                        direct_kept[value].add(k)
        assert erased_word == direct and kept_word == direct_kept
        assert len(erased_word) == profile["deletions"][omitted]
        erased_doubled = sum(len(group - set(DIAGONAL)) == 2 for group in erased_word.values())
        kept_doubled = sum(len(group - set(DIAGONAL)) == 2 for group in kept_word.values())
        assert erased_doubled == profile["deletion_doubles"][omitted]
        assert erased_doubled - kept_doubled <= len((erased_codes - kept_codes) - set(DIAGONAL))
        results.append([erased_doubled, kept_doubled])
    return results


def check(chart):
    start = process_time()
    cert_file = HERE.parent / "ABC" / f"{chart}.json"
    cert = json.loads(cert_file.read_bytes())
    coords = tuple(map(tuple, cert["coords"]))
    assert len(coords) == 6 and all(len(coord) == 3 for coord in coords)
    forms = reflection_forms(coords)
    all_rows = [difference(forms[i], forms[j]) for i, j in combinations(range(36), 2)]
    assert max(abs(gcd(*r)) for r in all_rows) < 29
    assert max(abs(x) for r in all_rows for x in r) < 29
    invalid_pairs = set(map(tuple, cert["invalid"]))
    invalid_triples = set(map(tuple, cert["triples"]))
    assert all(0 <= i < j < 36 and len(set(PAIRS[i] + PAIRS[j])) < 4 for i, j in invalid_pairs)
    assert all(0 <= i < j < k < 36 for i, j, k in invalid_triples)
    invalid_rows = {sign_primitive(difference(forms[i], forms[j])) for i, j in invalid_pairs}

    cuts = cert["cuts"]
    cut_reports = []
    for cut_idx, cut in enumerate(cuts):
        omitted = cut["v"]
        skipped = set(cut["skip"])
        supplied = set(map(tuple, cut["lines"]))
        assert 0 <= omitted < 6 and all(0 <= k < 36 for k in skipped)
        assert len(supplied) == len(cut["lines"])
        assert all(len(line) == 3 and line[:2] != (0, 0) and sign_primitive(line) == line for line in supplied)
        assert all(max(abs(value) for value in line) < 29 for line in supplied)
        original_codes = set(retained_codes(omitted, ()))
        remaining_codes = set(retained_codes(omitted, skipped))
        effective_skip = len((original_codes - remaining_codes) - set(DIAGONAL))
        represented = set()
        excluded = []
        categories = Counter()
        for i, j in combinations(sorted(remaining_codes), 2):
            if len(set(PAIRS[i] + PAIRS[j])) < 4:
                categories["overlap"] += 1
                continue
            row = difference(forms[i], forms[j])
            line = sign_primitive(row)
            if line[:2] == (0, 0):
                if line == (0, 0, 0):
                    categories["identically_zero"] += 1
                else:
                    assert not prime_factors_at_least_29(abs(row[2]))
                    categories["nonzero_constant"] += 1
                continue
            if line in supplied:
                categories["covered"] += 1
                represented.add(line)
                continue
            explanation = explain_impossible_line(forms, line)
            assert explanation, (chart, cut_idx, "uncovered collision", i, j, line)
            has_supplied_pair = line in invalid_rows or (0, 0, 0) in invalid_rows
            has_supplied_triple = any(restrict(forms[a], line) == restrict(forms[b], line) ==
                                      restrict(forms[c], line) for a, b, c in invalid_triples)
            assert has_supplied_pair or has_supplied_triple or explanation[0].startswith("low_"), (
                chart, cut_idx, "unregistered excluded line", line, explanation)
            categories[explanation[0]] += 1
            excluded.append([i, j, line, explanation, has_supplied_pair, has_supplied_triple])
        assert effective_skip + categories["identically_zero"] < 3, (
            chart, cut_idx, "could lose all 3 actual doubles", effective_skip, categories)
        cut_reports.append({
            "omitted": omitted, "skipped": sorted(skipped), "effective_off_diagonal_skips": effective_skip,
            "categories": categories, "excluded_witnesses": excluded,
            "supplemental_supplied_lines": sorted(supplied - represented),
        })

    params, lists = cert["params"], cert["lists"]
    assert len(params) == len(lists)
    represented_keys = set()
    crossing_details = []
    first_lines = cuts[0]["lines"]
    assert len(cert["choices"]) == len(cert["keys"]) == len(first_lines)
    for i, (first, choice, keys) in enumerate(zip(first_lines, cert["choices"], cert["keys"], strict=True)):
        assert 0 <= choice < len(cuts) - 1
        second = cuts[1 + choice]["lines"]
        assert len(second) == len(keys)
        for j, (left, key) in enumerate(zip(second, keys, strict=True)):
            assert 0 <= key < len(params)
            raw = cross(first, left)
            assert 0 < abs(raw[-1]) < 29, (chart, i, j, "nonunit crossing", raw)
            point = sign_primitive(raw)
            offset, values = int_coordinates(coords, point)
            assert dot(first, point) == dot(left, point) == 0
            assert tuple(params[key]) == (offset, point[2], point[0], point[1]), (
                chart, i, j, key, "unfaithful parameters or sign")
            assert tuple(lists[key]) == values, (chart, i, j, key, "unfaithful coordinate lift")
            represented_keys.add(key)
            crossing_details.append([i, j, 1 + choice, key, raw, point])
    assert represented_keys == set(range(len(params)))
    assert len({tuple(row) for row in params}) == len(params)

    characteristic_counts = Counter()
    distinct_ap_free_cases = Counter()
    code_case_count = 0
    near = []
    profiles = []
    fibre_registry_activations = [0, 0]
    for key, row in enumerate(lists):
        values = tuple(row)
        assert min(values) == 0
        exc = exceptional_primes(values)
        tested = []
        for p in [0, *exc]:
            outcome = physical(values, p)
            characteristics = code_deletion_checks(values, p, cuts, outcome)
            if characteristics is not None:
                code_case_count += len(cuts)
                code_outputs = tuple((2 * values[a] - values[b]) % p if p else 2 * values[a] - values[b]
                                     for a, b in PAIRS)
                registered_pair = any(code_outputs[i] == code_outputs[j] for i, j in invalid_pairs)
                registered_triple = any(code_outputs[i] == code_outputs[j] == code_outputs[k]
                                        for i, j, k in invalid_triples)
                assert not registered_pair or outcome["forbidden_overlap"]
                assert not registered_triple or outcome["triple_or_more"]
                fibre_registry_activations[0] += registered_pair
                fibre_registry_activations[1] += registered_triple
            else:
                registered_pair = registered_triple = None
            characteristic_counts[p] += 1
            if outcome["distinct"] and outcome["ap_free"]:
                distinct_ap_free_cases[p] += 1
                assert outcome["original"] > 27 or min(outcome["deletions"]) < 22, (
                    chart, "physical saturated obstruction", key, p, outcome)
                if outcome["original"] == 28 and min(outcome["deletions"]) >= 22:
                    near.append([key, p, outcome])
            tested.append([p, outcome, registered_pair, registered_triple, characteristics])
        profiles.append([key, tested])
    report = {
        "chart": chart, "cuts": cut_reports, "crossings": crossing_details,
        "intersection_count": len(crossing_details), "template_count": len(lists),
        "maximum_diameter": max(map(max, lists)),
        "maximum_crossing_determinant": max(abs(row[4][-1]) for row in crossing_details),
        "physical_profile_counts": characteristic_counts, "total_physical_profiles": sum(characteristic_counts.values()),
        "distinct_progression_free_profiles": sum(distinct_ap_free_cases.values()),
        "representative_code_deletion_checks": code_case_count,
        "registered_pair_and_triple_activations": fibre_registry_activations,
        "registered_invalid_pairs": len(invalid_pairs), "registered_triples": len(invalid_triples),
        "near_obstructions": near, "cpu_seconds": round(process_time() - start, 5),
    }
    (HERE / f"{chart}-comparison.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    (HERE / f"{chart}-profiles.json").write_text(json.dumps(profiles, separators=(",", ":")) + "\n", encoding="utf-8")
    for name, value in report.items():
        if name not in {"cuts", "crossings", "physical_profile_counts", "near_obstructions"}:
            print(name, value)
    print("near_obstructions", len(near))
    print("supplemental_supplied_lines_per_cut", [len(row["supplemental_supplied_lines"]) for row in cut_reports])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("chart", choices=["A", "B", "C"])
    check(parser.parse_args().chart)
