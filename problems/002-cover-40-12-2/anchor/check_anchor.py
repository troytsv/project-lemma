"""Enumerate four-block anchor types and check one-group rank bounds."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from json import dumps
from time import process_time


SHARED = tuple(mask for mask in range(1, 16) if mask.bit_count() > 1)
PERMUTATIONS = tuple(permutations(range(4)))


def relabel(shared, permutation):
    return tuple(sorted(sum(1 << permutation[i] for i in range(4) if mask >> i & 1) for mask in shared))


def canonical(shared):
    return min(relabel(shared, permutation) for permutation in PERMUTATIONS)


def weighted_histograms(masks, excess):
    if not masks:
        if excess == 0:
            yield ()
        return
    mask, *remaining = masks
    weight = mask.bit_count() - 1
    for count in range(excess // weight + 1):
        for tail in weighted_histograms(remaining, excess - count * weight):
            yield (mask,) * count + tail


def partitions(total, slots, minimum, maximum):
    if slots == 0:
        if total == 0:
            yield ()
        return
    for first in range(max(minimum, total - maximum * (slots - 1)), min(maximum, total // slots) + 1):
        for tail in partitions(total - first, slots - 1, first, maximum):
            yield (first,) + tail


@cache
def least_cost(rank_four, rows, memberships, other_floor, other_capacity):
    if other_floor > rows * other_capacity:
        return float("inf")
    full, remainder = divmod(other_floor, other_capacity) if other_capacity else (0, 0)
    return min(
        sum(a * (a - 1) for a in counts)
        + other_capacity * sum(counts[:full])
        + (remainder * counts[full] if remainder else 0)
        for counts in partitions(memberships, rows, 0, rank_four)
    )


def analyze(shared):
    group_sizes = tuple(11 - sum(mask >> i & 1 for mask in shared) for i in range(4))
    shared_floors = tuple(sum(4 - mask.bit_count() for mask in shared if mask >> i & 1) for i in range(4))
    rank_four_options = tuple(
        [m for m in range(g + 1) if least_cost(m, 11, 3 * m, 4 * (g - m) + floor, 11 - m) <= 5 * m]
        for g, floor in zip(group_sizes, shared_floors)
    )
    triple_missing = [15 ^ mask for mask in shared if mask.bit_count() == 3]
    triple_rule = None
    if len(triple_missing) == 2:
        missing_groups = {mask.bit_length() - 1 for mask in triple_missing}
        if len(missing_groups) == 1:
            group = next(iter(missing_groups))
            excess_if_separate = 2 * group_sizes[group] + sum(
                size - max(rank_four_options[i]) for i, size in enumerate(group_sizes) if i != group
            )
            assert group_sizes[group] >= 10 and excess_if_separate > 20
            triple_rule = "same_residual_required" if group_sizes[group] == 10 else "both_rank_four_excluded"
        else:
            forced_excess = sum(
                size if i in missing_groups else size - max(rank_four_options[i])
                for i, size in enumerate(group_sizes)
            )
            if forced_excess <= 20:
                assert forced_excess == 20
                assert not dense_rows_relaxation(shared, group_sizes, rank_four_options, missing_groups)
            triple_rule = "both_rank_four_excluded"
    return {
        "shared_masks": shared,
        "exclusive_group_sizes": group_sizes,
        "rank_four_options_in_each_exclusive_group": rank_four_options,
        "two_triple_rank_four_rule": triple_rule,
    }


def dense_rows_relaxation(shared, sizes, options, missing_groups):
    common_groups = [i for i in range(4) if i not in missing_groups]
    rank_four = [max(options[i]) for i in common_groups]
    higher = [sizes[i] - max(options[i]) for i in common_groups]
    double = next(mask for mask in shared if mask.bit_count() == 2)
    in_double = [double >> i & 1 for i in common_groups]

    def free_slots(capacity):
        return [
            counts for counts in product(
                range(capacity + 1), range(capacity + 1),
                range(min(capacity, higher[0]) + 1), range(min(capacity, higher[1]) + 1), range(2)
            ) if sum(counts) <= capacity
        ]

    first, second = [free_slots(11 - sizes[i]) for i in sorted(missing_groups)]
    for rows in product(first, second):
        possible = True
        for group in range(2):
            m = rank_four[group]
            used_a = sum(row[group] for row in rows)
            used_b = sum(row[group + 2] + in_double[group] * row[4] for row in rows)
            # Each forced row contains its own triple, which hits both common anchors.
            forced_cost = sum(row[group] * (row[group] + row[group + 2] + in_double[group] * row[4]) for row in rows)
            ordinary_cost = least_cost(m, 9, 3 * m - used_a, 4 * higher[group] + 2 * in_double[group] - used_b, 11 - m)
            possible &= forced_cost + ordinary_cost <= 5 * m
        if possible:
            return True
    return False


def main():
    start = process_time()
    histograms = set(weighted_histograms(SHARED, 5))
    direct = {
        shared
        for count in range(1, 6)
        for shared in combinations_with_replacement(SHARED, count)
        if sum(mask.bit_count() - 1 for mask in shared) == 5
    }
    assert histograms == direct
    orbits = sorted({canonical(shared) for shared in histograms})
    fixed_counts = [sum(relabel(shared, permutation) == shared for shared in histograms) for permutation in PERMUTATIONS]
    assert sum(fixed_counts) == len(orbits) * len(PERMUTATIONS)
    records = [analyze(shared) for shared in orbits]
    group_cap_distribution = Counter(
        (size, max(options))
        for record in records
        for size, options in zip(record["exclusive_group_sizes"], record["rank_four_options_in_each_exclusive_group"])
    )
    print(dumps({
        "labeled_histograms": len(histograms),
        "anchor_orbits": len(orbits),
        "burnside_fixed_point_counts": dict(sorted(Counter(fixed_counts).items())),
        "anchor_orbits_by_shared_point_count": dict(sorted(Counter(map(len, orbits)).items())),
        "exclusive_group_size_and_max_rank_four_counts": [
            {"size": size, "max_rank_four": cap, "count": count}
            for (size, cap), count in sorted(group_cap_distribution.items())
        ],
        "two_triple_rank_four_rules": dict(sorted(Counter(
            record["two_triple_rank_four_rule"] for record in records if record["two_triple_rank_four_rule"]
        ).items())),
        "cases": records,
        "process_cpu_seconds": process_time() - start,
    }, indent=2))


if __name__ == "__main__":
    main()
