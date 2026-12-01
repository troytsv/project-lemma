#!/usr/bin/env python3
"""Replay the finite parts of the fourteen-block deficit certificate.

The JSON seeds and the published Barker geometry are shared inputs with Lean.
This checker builds labelled blocks and covers every pair directly. It scans all
fourteen-bit masks, independently of the Lean hitting-set search. The compactness
argument and transport of the obstruction are handled by the Lean proof.
"""

import json
from itertools import combinations
from pathlib import Path
from time import perf_counter, process_time


VERTICES = range(14)
BARKER = (
    (9, 10, 11, 12),
    (0, 5, 7, 11),
    (3, 4, 5, 12),
    (6, 7, 8, 12),
    (2, 5, 8, 9),
    (2, 4, 6, 11),
    (1, 5, 6, 10),
    (2, 3, 7, 10),
    (0, 4, 8, 10, 13),
    (1, 4, 7, 9),
    (1, 3, 8, 11),
    (0, 3, 6, 9, 13),
    (0, 1, 2, 12, 13),
    (5, 7, 11, 13),
)
BARKER_WEIGHTS = (5, 3, 5, 5, 5, 5, 5, 5, 6, 5, 5, 6, 6, 3)
PRICES = (3, 5, 5, 5, 5, 6, 5, 6, 5, 5, 5, 6, 5, 3)
COSTS = (0, 27, 33, 18, 3, 9, 36, 21, 6, 12, 18, 24, 9, 15, 21, 27,
         12, 18, 24, 30, 15)
EXCEPTIONAL = {1, 2, 6, 7, 11, 14, 15, 18, 19}


class CheckFailed(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise CheckFailed(message)


def barker_mask(vertices):
    return sum(1 << vertex for vertex in vertices)


def verify_prices(barker):
    good_rows = [edge for edge, weight in zip(BARKER, BARKER_WEIGHTS) if weight == 5]
    require(len(good_rows) == 9 and all(len(edge) == 4 for edge in good_rows),
            "the modular argument requires nine four-vertex rows")
    require(sum(PRICES) == 69, "wrong total price")
    for vertex, price in enumerate(PRICES):
        require(sum(vertex in edge for edge in good_rows) <= price,
                f"good-row degree exceeds the price at vertex {vertex}")

    good_masks = [barker_mask(edge) for edge in good_rows]
    checked = 0
    for mask in range(1 << len(VERTICES)):
        if not all(mask & edge for edge in barker):
            continue
        price = sum(cost for i, cost in enumerate(PRICES) if mask & (1 << i))
        modular_charge = sum(((mask & row).bit_count() - 1) % 3 for row in good_masks)
        require(21 + modular_charge <= price, f"underpriced compatible mask {mask}")
        checked += 1
    require(checked == 9002, f"expected 9002 compatible masks, got {checked}")
    return checked


def target(k):
    return 23 * k // 7 - (k % 21 in EXCEPTIONAL)


def modular_price(k, n):
    return 21 * n + 9 * ((4 * k - n) % 3)


def verify_residue(k, claimed):
    ceiling = 23 * k // 7
    # Larger orders cannot satisfy even 21*n <= 69*k.
    admissible = [n for n in range(ceiling + 1) if modular_price(k, n) <= 69 * k]
    require(claimed == max(admissible), f"wrong modular ceiling at capacity {k}")


def verify_cover(k, expected_order, masks, counts):
    require(len(counts) == len(masks), "wrong number of multiplicities")
    require(all(type(count) is int and count >= 0 for count in counts),
            f"invalid multiplicity at capacity {k}")
    points = [mask for mask, count in zip(masks, counts) for _ in range(count)]
    require(len(points) == expected_order, f"wrong order at capacity {k}")

    blocks = [
        [point for point, mask in enumerate(points) if mask & (1 << vertex)]
        for vertex in VERTICES
    ]
    require(all(len(block) <= k for block in blocks), f"overfull block at capacity {k}")
    covered = {pair for block in blocks for pair in combinations(block, 2)}
    require(len(covered) == expected_order * (expected_order - 1) // 2,
            f"uncovered point pair at capacity {k}")


def expect_rejected(check, message, *args):
    try:
        check(*args)
    except CheckFailed as failure:
        require(str(failure) == message, f"negative control failed unexpectedly: {failure}")
    else:
        raise CheckFailed(f"negative control was accepted: {message}")


def main():
    wall_start = perf_counter()
    cpu_start = process_time()
    path = Path(__file__).with_name("seeds.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    base, masks, step, rows = (data[key] for key in ("base", "masks", "step", "rows"))
    require(base == 21 and len(rows) == 21, "expected one seed per residue at base 21")
    require(len(masks) == len(set(masks)) == len(step) == 17, "invalid incidence masks")
    require(all(type(mask) is int and 0 < mask < (1 << len(VERTICES)) for mask in masks),
            "incidence mask outside the fourteen vertices")

    barker = tuple(map(barker_mask, BARKER))
    require(tuple(masks[:14]) == barker, "the first fourteen masks must be Barker's")
    require(tuple(step) == BARKER_WEIGHTS + (0, 0, 0), "invalid replication weights")
    require(sum(step) == 69, "the replication step must add 69 points")
    require(all(sum(weight for mask, weight in zip(masks, step) if mask & (1 << i)) == 21
                for i in VERTICES), "the replication step must add 21 to each block")
    require(all(a & b for a, b in combinations(masks, 2)), "disjoint incidence types")

    compatible = verify_prices(barker)
    checked_covers = 0
    for residue, seed in enumerate(rows):
        require(len(seed) == len(masks), f"wrong seed length at residue {residue}")
        k = base + residue
        verify_residue(k, target(k))
        require(69 * k - 21 * target(k) == COSTS[residue],
                f"incorrect listed cost at residue {residue}")
        # Under (k,n) -> (k+21,n+69), the remainder argument gains 15,
        # both sides of the price inequality gain 1449, and the ceiling gains 69.
        for q in range(3):
            capacity = k + 21 * q
            order = target(k) + 69 * q
            require(order == target(capacity), f"wrong target at capacity {capacity}")
            counts = [initial + q * increment for initial, increment in zip(seed, step)]
            verify_cover(capacity, order, masks, counts)
            checked_covers += 1

    overfull_seed = rows[0].copy()
    overfull_seed[0] += 1
    expect_rejected(verify_cover, "overfull block at capacity 21",
                    base, target(base) + 1, masks, overfull_seed)
    expect_rejected(verify_residue, "wrong modular ceiling at capacity 22",
                    base + 1, target(base + 1) + 1)
    print(f"Verified {checked_covers} labelled covers, {compatible} compatible masks, "
          "and all 21 residue ceilings and costs.")
    print("Rejected two controls: an overfull seed and a raised exceptional ceiling.")
    print(f"Wall {perf_counter() - wall_start:.3f} s, CPU {process_time() - cpu_start:.3f} s.")


if __name__ == "__main__":
    main()
