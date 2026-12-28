"""Exact finite checks for Latin rectangle scores, layouts and rounded heights.

Run with Python 3.11 or later. The examples do not certify asymptotic bounds.
The two original control scripts use opposite conventions for the input to
imbalance. Compare them through row inversion on the same displayed boards.
"""
from fractions import Fraction
from pathlib import Path
from runpy import run_path


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    here = Path(__file__).resolve().parent
    displayed = run_path(str(here / "boards.py"), run_name="__main__")
    positions = run_path(str(here / "literal.py"), run_name="__main__")

    def compare(text):
        rows = tuple(tuple(map(int, row)) for row in text)
        inverse = positions["inv"](rows)
        assert positions["latin"](rows) and positions["latin"](inverse)
        actual = displayed["imbalance"](rows)
        wrong = displayed["imbalance"](inverse)
        assert actual == positions["split"](rows) == positions["imbalance"](inverse)
        assert wrong == positions["split"](inverse) == positions["imbalance"](rows)
        return actual, wrong

    small, large = compare(("1203", "2031"))
    assert (small, large) == (Fraction(16, 3), Fraction(20, 3))
    assert small <= large and not large <= small
    assert compare(("0213", "2130", "1302")) == (4, 8)
    assert compare(("01423", "14230", "42301")) == (12, 8)

    # Each rounding selects its own width even at a common height.
    height, ceil_width, floor_width = positions["dims"](Fraction(7, 10), 3)
    assert (height, ceil_width, floor_width) == (3, 4, 5)
    slope = Fraction(7, 10)
    assert slope * ceil_width < height < slope * floor_width
    print("PASS three shared boards, reversed comparison and different rounded widths")


if __name__ == "__main__":
    main()
