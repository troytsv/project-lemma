"""Literal finite controls for the median lower bound from Problem 010.

The normalized check includes the finite height/width correction. Convergence
and the lower bound on the common limit are separate mathematical statements.
"""

from fractions import Fraction
from itertools import accumulate, combinations


def median_weight(position, width):
    twice_midpoint = 2 * position + 1
    if twice_midpoint < width:
        return 1
    if twice_midpoint > width:
        return -1
    return 0


def ordered_energy(weights, positions):
    return -sum(
        weights[u] * weights[v] * abs(positions[u] - positions[v])
        for u in range(len(weights))
        for v in range(len(weights))
    )


def cut_energy(weights, row):
    # A cut follows each proper prefix of the displayed row.
    return 2 * sum(prefix**2 for prefix in accumulate(weights[u] for u in row[:-1]))


def check_layout(rows, *, latin, expected_energies):
    """Rows list symbols in position order. Repeated columns are allowed in a layout."""
    height = len(rows)
    width = len(rows[0])
    symbols = range(width)
    assert height >= 2 and width >= 1
    assert all(sorted(row) == list(symbols) for row in rows)
    assert all(len(set(column)) == height for column in zip(*rows)) == latin

    positions = [tuple(row.index(u) for u in symbols) for row in rows]
    weights = tuple(median_weight(pos, width) for pos in positions[0])
    assert sum(weights) == 0
    energies = tuple(ordered_energy(weights, pos) for pos in positions)
    assert energies == tuple(cut_energy(weights, row) for row in rows)
    assert energies == expected_energies
    exact_median_energy = Fraction(width * (width**2 + (2 if width % 2 == 0 else -1)), 6)
    assert energies[0] == exact_median_energy
    assert all(energy >= 0 for energy in energies)

    center = Fraction(height * (width + 1), 3)
    imbalance = sum(
        abs(sum(abs(pos[u] - pos[v]) for pos in positions) - center)
        for u, v in combinations(symbols, 2)
    )
    assert sum(energies) <= 2 * imbalance + width * center
    assert 12 * imbalance >= width**3 - width - 2 * height * width * (width + 1)
    assert Fraction(imbalance, width**3) + Fraction(height, width) >= Fraction(1, 12)
    return weights, imbalance


def main():
    even_latin = ((1, 2, 0, 3), (2, 3, 1, 0))
    weights, imbalance = check_layout(even_latin, latin=True, expected_energies=(12, 4))
    assert imbalance == Fraction(8, 3)

    # Confusing entries with positions leaves a balanced vector of the wrong energy.
    wrong_orientation = tuple(median_weight(u, 4) for u in even_latin[0])
    first_positions = tuple(even_latin[0].index(u) for u in range(4))
    assert sum(wrong_orientation) == 0
    assert ordered_energy(wrong_orientation, first_positions) == 4
    assert ordered_energy(weights, first_positions) == 12
    print("PASS even Latin rows and inverse-orientation control")

    odd_latin = ((1, 2, 0, 3, 4), (2, 3, 1, 4, 0))
    weights, _ = check_layout(odd_latin, latin=True, expected_energies=(20, 4))
    assert weights[0] == 0
    wrong_median = (1, *weights[1:])
    odd_positions = tuple(odd_latin[0].index(u) for u in range(5))
    assert sum(wrong_median) == 1
    assert ordered_energy(wrong_median, odd_positions) == 20
    assert cut_energy(wrong_median, odd_latin[0]) == 36
    print("PASS odd Latin rows and zero-median control")

    # The corrected layout bound includes width one. We also test the finite
    # arithmetic on these arrays outside the Latin hypothesis of our finite lemma.
    check_layout((odd_latin[0], odd_latin[0]), latin=False, expected_energies=(20, 20))
    _, singleton_imbalance = check_layout(((0,), (0,)), latin=False, expected_energies=(0, 0))
    assert singleton_imbalance == 0
    # Dropping the finite width correction fails on the actual width-four Latin rows.
    assert 12 * imbalance == 32 < 4**3 - 4
    assert imbalance / 4**3 == Fraction(1, 24) < Fraction(1, 12)
    assert imbalance / 4**3 + Fraction(2, 4) >= Fraction(1, 12)
    print("PASS general layouts, width-one boundary and finite width correction")


if __name__ == "__main__":
    main()
