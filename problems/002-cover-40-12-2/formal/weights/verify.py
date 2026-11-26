"""Verify the projected rank-five arithmetic certificates with exact rationals."""

import argparse
import json
from fractions import Fraction
from pathlib import Path
from time import process_time

F = Fraction
WITNESSES = Path(__file__).with_name("witnesses.json")


def histograms(total, largest):
    if largest == 0:
        if total == 0:
            yield ()
        return
    for count in range(total // largest + 1):
        for smaller in histograms(total - count * largest, largest - 1):
            yield (*smaller, count)


def margin(partition, weights, t, transfer):
    saturated = partition.count(5)
    projection = F(saturated, 36 - 6 * saturated)
    low_norm = F(44, 15) - projection
    high_norm = F(10, 3) - 4 * projection
    low_shift = F(1, 15) + projection
    mixed_shift = F(1, 3) + 2 * projection
    high_shift = F(2, 3) + 4 * projection
    low_linear = 1 - 2 * low_shift

    sizes = partition[saturated:]
    rows = [(size, weights[size - 1], 20 - 4 * size) for size in sizes]
    trace = 20 * low_norm + high_norm * sum(weight for _, weight, _ in rows)
    if trace <= 0:
        raise ValueError("nonpositive trace")

    energy = 20 * low_norm**2 + 380 * low_shift**2 + 100 * low_linear + 52 + 54 * t
    for i, (size, weight, budget) in enumerate(rows):
        energy += 40 * mixed_shift**2 * weight + high_norm**2 * weight**2
        remaining = {budget: F(0)}
        mixed_limit = min(3, 5 // size)
        slack = 2 * weight * (mixed_limit - 2 * mixed_shift) - size * (low_linear + t)
        for j, (other_size, other_weight, other_budget) in enumerate(rows):
            if i == j:
                continue
            direction = {(1, 4): 1, (4, 1): -1}.get((size, other_size), 0)
            cap = min(3, other_budget // size)
            costs = [
                weight * other_weight * (e - high_shift)**2 + direction * transfer * e
                for e in range(cap + 1)
            ]
            next_remaining = {}
            for space, accumulated in remaining.items():
                for e in range(min(cap, space // other_size) + 1):
                    key = space - e * other_size
                    value = accumulated + costs[e]
                    if key not in next_remaining or value > next_remaining[key]:
                        next_remaining[key] = value
            remaining = next_remaining
        energy += max(score + slack * space for space, score in remaining.items())
    return trace**2 / (14 - saturated) - energy


def verify(data):
    expected = {
        tuple(size for size in range(5, 0, -1) for _ in range(histogram[size - 1]))
        for histogram in histograms(20, 5)
    }
    if len(expected) != 192:
        raise ValueError(f"partition generator returned {len(expected)} partitions")
    observed = set()
    minimum = None
    for row in data:
        partition = tuple(row["partition"])
        if any(type(size) is not int for size in partition) or partition not in expected:
            raise ValueError(f"invalid partition {partition}")
        if partition in observed:
            raise ValueError(f"duplicate partition {partition}")
        observed.add(partition)
        weights = tuple(F(value) for value in row["weights"])
        t = F(row["t"])
        transfer = F(row["dual"])
        if len(weights) != 5 or any(weight < 0 for weight in weights) or not 0 <= t <= 1:
            raise ValueError(f"invalid weights or t for {partition}")
        if t != 0:
            raise ValueError(f"nonzero t for {partition} would require an extra incidence bound")
        claimed_margin = F(row["margin"])
        computed_margin = margin(partition, weights, t, transfer)
        if computed_margin <= 0 or computed_margin != claimed_margin:
            raise ValueError(f"invalid margin for {partition}: {computed_margin}")
        minimum = computed_margin if minimum is None else min(minimum, computed_margin)
    if observed != expected:
        raise ValueError(f"coverage expected {len(expected)} partitions, found {len(observed)}")
    return len(observed), minimum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", nargs="?", default=WITNESSES, type=Path)
    args = parser.parse_args()
    start = process_time()
    try:
        data = json.loads(args.witnesses.read_text(encoding="utf-8"), parse_float=reject_float)
        count, minimum = verify(data)
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as error:
        parser.exit(1, f"Verification failed: {error}\n")
    print(f"Verified {count}/192 partitions. Minimum margin {minimum}. CPU {process_time() - start:.3f} s.")


def reject_float(value):
    raise ValueError(f"JSON float {value} must be an exact rational string")


if __name__ == "__main__":
    main()
