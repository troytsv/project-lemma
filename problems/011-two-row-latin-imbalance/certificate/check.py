"""Validate the two full-shortfall certificates using integer arithmetic."""
import json
from fractions import Fraction
from pathlib import Path


def verify(table):
    m = table["m"]
    scale = table["scale"]
    amplitude = table["amplitude"]
    waves = table["waves"]
    potential = table["potential"]
    terms = table["coefficients"]
    if not (m > 0 and m % 3 == 0 and amplitude > 0 and scale > 0):
        raise ValueError("invalid mesh or scale")
    if not (len(potential) == m + 1 and waves and all(len(w) == 2 * m for w in waves)):
        raise ValueError("array length")
    if not all(isinstance(c, int) and c >= 0 and 0 <= k <= l < len(waves) for k, l, c in terms):
        raise ValueError("term index or weight")
    correlation = []
    for wave in waves:
        if not all(isinstance(z, int) and abs(z) <= amplitude for z in wave):
            raise ValueError("wave amplitude")
        doubled = wave + wave
        correlation.append([sum(x * y for x, y in zip(wave, doubled[d:])) for d in range(m + 1)])
    if not all(isinstance(z, int) for z in potential):
        raise ValueError("nonintegral potential")
    corr_scale = 2 * m * amplitude**2
    den = 2 * scale * corr_scale**2
    threshold = 2 * m // 3
    def numerator(i, j):
        value = 2 * corr_scale**2 * (potential[i] + potential[j])
        for k, l, c in terms:
            a, b = correlation[k], correlation[l]
            value += c * (a[i] * b[j] + b[i] * a[j])
        return value

    for i in range(m + 1):
        for j in range(m + 1):
            if m * numerator(i, j) > den * max(0, threshold - i - j):
                raise ValueError(f"minorant exceeds shortfall at vertex {(i, j)}")
    for i in range(threshold):
        j = threshold - i - 1
        if numerator(i, j) + numerator(i + 1, j + 1) > 0:
            raise ValueError(f"threshold diagonal {(i, j)}")

    # Integrate (1-a)F(a) cell by cell, from the two endpoint values.
    mass = sum((3 * (m - i) - 1) * potential[i] + (3 * (m - i) - 2) * potential[i + 1]
               for i in range(m))
    bound = Fraction(2 * mass, 3 * m**2 * scale)
    if bound != Fraction(table["bound"]):
        raise ValueError("stated bound differs from the integrated potential")
    return bound


if __name__ == "__main__":
    for path in sorted(Path(__file__).parent.glob("dual-*.json")):
        bound = verify(json.loads(path.read_text(encoding="ascii")))
        print(f"{path.name}  {bound}  above 5/48 by {bound - Fraction(5,48)}")
