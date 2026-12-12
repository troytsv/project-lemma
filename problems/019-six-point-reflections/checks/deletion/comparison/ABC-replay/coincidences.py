"""Check all cross-identifier modular coincidences and two altered-input controls."""

from itertools import combinations
import json
from math import gcd
from time import process_time

from check import HERE, PAIRS, cross, physical, prime_factors_at_least_29, reflection_forms, retained_codes


def certificate(chart):
    return json.loads((HERE.parent / "ABC" / f"{chart}.json").read_bytes())


def same_field_coordinates(p, left, right):
    assert left[1] % p and right[1] % p
    correct = lambda row: tuple(((value - row[0]) * pow(row[1], -1, p)) % p for value in row[2])
    return correct(left) == correct(right)


def check(chart):
    data = certificate(chart)
    audit = json.loads((HERE / f"{chart}-comparison.json").read_bytes())
    params = [(a, d, tuple(coords), x, y) for (a, d, x, y), coords in zip(data["params"], data["lists"], strict=True)]
    aliases = []
    for (i, left), (j, right) in combinations(enumerate(params), 2):
        _, d1, coords1, x1, y1 = left
        _, d2, coords2, x2, y2 = right
        compatibility = gcd(x1 * d2 - x2 * d1, y1 * d2 - y2 * d1)
        assert compatibility, (chart, i, j, "rational duplicate")
        for p in prime_factors_at_least_29(compatibility):
            assert same_field_coordinates(p, left, right)
            assert physical(coords1, p) == physical(coords2, p)
            aliases.append([i, j, p])

    projected_lines = sorted({tuple(row) for cut in data["cuts"] for row in cut["lines"]})
    line_aliases = []
    for l1, l2 in combinations(projected_lines, 2):
        minors = cross(l1, l2)
        compatibility = gcd(*minors)
        assert compatibility, (chart, l1, l2, "rational duplicate line")
        for p in prime_factors_at_least_29(compatibility):
            assert all(m % p == 0 for m in minors)
            line_aliases.append([l1, l2, p])

    first, second, cut, key, raw, point = audit["crossings"][0]
    corrupted_key = (key + 1) % len(params)
    _, swapped_scale, _, swapped_x, swapped_y = params[corrupted_key]
    assert tuple(point) != (swapped_x, swapped_y, swapped_scale)
    alteration = {"first": first, "second": second, "cut": cut, "expected": key, "altered": corrupted_key}

    strong_cut_index = next(i for i, receipt in enumerate(audit["cuts"])
                            if receipt["effective_off_diagonal_skips"] + receipt["categories"].get("identically_zero", 0) == 2)
    strong_cut = data["cuts"][strong_cut_index]
    forms = reflection_forms(data["coords"])
    existing = retained_codes(strong_cut["v"], strong_cut["skip"])
    zero_codes = {k for i, j in combinations(existing, 2)
                  if len(set(PAIRS[i] + PAIRS[j])) == 4 and forms[i] == forms[j] for k in (i, j)}
    extra_off_code = next(i for i in existing if PAIRS[i][0] != PAIRS[i][1] and i not in zero_codes)
    all_off = {i for i in retained_codes(strong_cut["v"], []) if PAIRS[i][0] != PAIRS[i][1]}
    altered = set(strong_cut["skip"]) | {extra_off_code}
    altered_retained = retained_codes(strong_cut["v"], altered)
    altered_zero_count = sum(len(set(PAIRS[i] + PAIRS[j])) == 4 and forms[i] == forms[j]
                             for i, j in combinations(altered_retained, 2))
    assert len(all_off & altered) + altered_zero_count == 3
    return {
        "chart": chart, "field_aliases": aliases, "line_aliases": line_aliases,
        "altered_key_rejected": alteration,
        "altered_skip_breaks_coverage_budget": [strong_cut_index, extra_off_code],
    }


if __name__ == "__main__":
    start = process_time()
    results = [check(chart) for chart in "BAC"]
    report = {"charts": results, "cpu_seconds": round(process_time() - start, 5)}
    (HERE / "coincidences.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    for item in results:
        print(item["chart"], "direction aliases", len(item["field_aliases"]), "line aliases", len(item["line_aliases"]))
    print("cpu_seconds", report["cpu_seconds"])
