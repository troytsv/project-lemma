"""Mutation and physical-rank controls for the full-kernel checker."""
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from check import verify


def rejected(table, marker):
    try:
        verify(table)
    except ValueError as error:
        if marker in str(error):
            return
        raise
    raise AssertionError(f"accepted corruption of {marker}")


def main():
    base = Path(__file__).parent
    files = sorted(base.glob("dual-*.json"))
    if len(files) != 2:
        raise AssertionError("expected two certificates")
    bounds = []
    for path in files:
        table = json.loads(path.read_text(encoding="ascii"))
        bounds.append(verify(table))
        broken = deepcopy(table)
        broken["coefficients"][0][2] *= -1
        rejected(broken, "weight")
        broken = deepcopy(table)
        broken["potential"][0] += broken["scale"]
        rejected(broken, "vertex")
        broken = deepcopy(table)
        broken["bound"] = "1/8"
        rejected(broken, "stated bound")
    if bounds != [Fraction(9180283,86400000), Fraction(1047949,9600000)]:
        raise AssertionError("physical endpoint changed")

    # The bilinear function (1-s)(1-t) agrees with the local shortfall
    # max(1-s-t,0) at every corner, and exceeds it along the open diagonal.
    for s, t in [(0,0), (0,1), (1,0), (1,1)]:
        assert (1-s)*(1-t) == max(1-s-t, 0)
    s = t = Fraction(1,2)
    assert (1-s)*(1-t) > max(1-s-t, 0)

    for q in range(1,6):
        n = 48*q
        for shift in (1, n//3, n//2):
            row = [(i+shift) % n for i in range(n)]
            d = [j-i+abs(row[i]-row[j]) for i,j in combinations(range(n),2)]
            three_imbalance = sum(abs(3*a-2*(n+1)) for a in d)
            three_shortfall = 2*n*n + 2*sum(max(0, 2*n-3*a) for a in d)
            assert bounds[-1]*3*n**3 <= three_shortfall <= three_imbalance+2*n*(n+1)
    print("PASS six corruptions, cut-cell interior control, 15 physical rectangles")


if __name__ == "__main__":
    main()
