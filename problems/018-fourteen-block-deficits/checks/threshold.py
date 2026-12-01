#!/usr/bin/env python3
"""Check the cutoff arithmetic and labelled lower witnesses independently of Lean."""

import json
from fractions import Fraction
from pathlib import Path
from time import perf_counter, process_time

from verify import (EXCEPTIONAL, expect_rejected, require, target, verify_cover,
                    verify_residue)


# Incidence masks of the two archived La Jolla coverings also used in SmallSeeds.
ARCHIVED = {
    10: (
        (15, 113, 897, 1170, 1316, 1608, 2244, 2328, 2594, 4562, 4660, 4776,
         7181, 8360, 8724, 12610, 15361),
        (2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 3, 3),
    ),
    14: (
        (15, 241, 786, 1348, 1414, 2760, 3106, 4644, 5144, 5272, 5297,
         6401, 8488, 9729, 10260, 10892, 12354, 12674),
        (3, 4, 3, 3, 1, 4, 3, 3, 1, 2, 1, 3, 3, 3, 3, 1, 3, 1),
    ),
}
EXPECTED_LAST = {1: 148, 2: 296, 6: 363, 11: 74, 15: 141, 18: 60, 19: 208}


def check_constants(mass):
    cap = 6300
    require(Fraction(mass, cap) == Fraction(1724, 525), "wrong test ratio")
    epsilon = 69 - Fraction(mass, 300)
    require(epsilon == Fraction(1, 25), "wrong mass shortfall")
    a = Fraction(4 * cap - mass, 3)
    b = Fraction(5 * cap - mass, 4)
    excess = 14 * cap - 4 * mass
    deficit_min = 5 * a - cap
    require((a, b, excess, deficit_min) == (1504, 2703, 5448, 1220),
            "rank or deficit constants differ")
    require(mass - excess > 10 * a, "fewer than eleven fours permitted")
    require(4 * mass > 13 * cap, "rank-four star or vertex coverage fails")
    for t in range(11, 15):
        require((t - 9) * (56 - 4 * t) > t * (13 - t),
                f"low-deficit degree profile survives at t={t}")

    require(14 * a - mass < deficit_min, "zero high edges survive")
    singleton_min = deficit_min + mass - 13 * a
    singleton_max_deficit = 13 * a - mass + max(b, Fraction(excess, 2))
    require(3 * singleton_min > excess and 8 * deficit_min > 3 * singleton_max_deficit,
            "one high edge survives")
    pair_shift = mass - 12 * a
    pair_min = deficit_min + pair_shift
    require(2 * pair_min > excess and pair_min + 2 * (pair_min - b) > excess,
            "two high edges can include rank seven or two rank-six edges")
    require(4 * deficit_min > 3 * (Fraction(excess + b, 2) - pair_shift),
            "five-six pair survives")
    pair_deficit = excess - pair_shift
    require(7 * deficit_min > 3 * pair_deficit, "quint intersection may exceed two")
    require(6 * a - pair_deficit > 2 * (cap - pair_shift - 2 * deficit_min),
            "quint intersection of size two survives")
    require(3 * a > cap - pair_shift, "three fours through the shared vertex survive")
    low_pair = Fraction(5 * deficit_min + 2 * pair_shift - a + cap - excess, 2)
    principal_min = low_pair - b
    require(principal_min > 5 * cap - mass - 4 * principal_min and
            3 * principal_min > 2 * a + 4 * cap - mass,
            "saturation fails for a quint pair with at most one incident four")
    remaining = cap - pair_shift - 2 * a
    require(2 * remaining < a, "remaining fours can meet twice")
    require(3 * remaining < Fraction(5 * deficit_min, 3) + pair_shift - b,
            "a remaining four can meet a quint twice")

    high_min = deficit_min + mass - 11 * a
    delta = excess - high_min
    require((high_min, delta) == (5364, 84), "wrong eleven-four high mass range")
    require(4 * deficit_min > 3 * (deficit_min + delta) and
            6 * a - cap > deficit_min + delta and a > deficit_min + 3 * delta,
            "outside profile margin fails")
    require(11 * Fraction(delta, 3) < deficit_min, "all eleven fours can be clean")
    # The principal-weight lower bounds and both tests are affine on each triangle.
    for high in (high_min, excess):
        for leftover in (0, excess - high, 3 * (high - high_min)):
            principal = Fraction(high - leftover, 2)
            other = high - leftover - b
            budget = 5 * cap - mass - 4 * principal
            require(other > budget and cap - principal - leftover - budget > 2 * a,
                    "eleven-four quint saturation margin fails")


def floor_order(k):
    return 23 * k // 7


def candidate_capacities(exceptional):
    # The arithmetic range follows from k < 75r and r <= 6.
    candidates = []
    for k in range(6, 450):
        v, remainder = divmod(23 * k, 7)
        require((1724 * k > 525 * v) == (k < 75 * remainder),
                f"ratio and remainder disagree at {k}")
        verify_residue(k, target(k))
        if k % 21 in exceptional and k < 75 * remainder:
            candidates.append(k)
    last = {r: max(k for k in candidates if k % 21 == r)
            for r in {k % 21 for k in candidates}}
    require(last == EXPECTED_LAST and len(candidates) == 63, "wrong arithmetic candidate set")
    return candidates


def replicates_floor(k, larger):
    if larger < k or larger % k or larger % 21 not in EXCEPTIONAL:
        return False
    factor = larger // k
    return factor * floor_order(k) == floor_order(larger)


def check_replication(candidates):
    # C(19,6,2)=15 is a separate published exclusion, not computed here.
    remaining = [k for k in candidates if k != 6]
    largest = {k: max(j for j in remaining if replicates_floor(k, j)) for k in remaining}
    maximal = tuple(k for k, j in largest.items() if k == j)
    require(len(remaining) == 62 and len(maximal) == 48 and max(maximal) == 363,
            "wrong maximal replication set")
    for k, j in largest.items():
        require(j // k * (23 * k % 7) < 7 and j in maximal,
                f"invalid replication from {k} to {j}")
    require(replicates_floor(18, 90) and not replicates_floor(15, 60),
            "replication control did not distinguish a floor carry")
    return remaining, maximal


def check_lower_witnesses():
    data = json.loads(Path(__file__).with_name("seeds.json").read_text(encoding="utf-8"))
    base, masks, step, rows = (data[key] for key in ("base", "masks", "step", "rows"))
    require(base == 21 and sum(step) == 69, "wrong physical replication step")
    require(all(sum(n for p, n in zip(masks, step) if p & (1 << i)) == 21
                for i in range(14)), "physical replication must load every block by 21")
    sampled = [*range(6, 42), 363, 364]
    for k in sampled:
        if k in ARCHIVED:
            kmasks, counts = ARCHIVED[k]
        else:
            # Subtract one period for the small rows, and add periods above the seeds.
            periods, r = divmod(k - base, base)
            kmasks = masks
            counts = [n + periods * w for n, w in zip(rows[r], step)]
        verify_cover(k, target(k), kmasks, counts)
    kmasks, counts = ARCHIVED[14]
    expect_rejected(verify_cover, "wrong order at capacity 14", 14, target(14) + 1, kmasks, counts)
    return len(sampled)


def main():
    wall_start, cpu_start = perf_counter(), process_time()
    check_constants(20688)
    candidates = candidate_capacities(EXCEPTIONAL)
    remaining, maximal = check_replication(candidates)
    covers = check_lower_witnesses()
    expect_rejected(check_constants, "wrong test ratio", 20687)
    expect_rejected(candidate_capacities, "wrong arithmetic candidate set", EXCEPTIONAL - {6})
    print(f"Verified exact cutoff constants, {len(candidates)} arithmetic cases, and {covers} labelled covers.")
    print(f"Using the published k=6 exclusion leaves {len(remaining)} cases and {len(maximal)} maximal replication tests.")
    print("Maximal capacities:", ", ".join(map(str, maximal)))
    print("Rejected controls for the test mass, exceptional residues, a floor carry, and an inflated cover order.")
    print(f"Wall {perf_counter() - wall_start:.3f} s, CPU {process_time() - cpu_start:.3f} s.")


if __name__ == "__main__":
    main()
