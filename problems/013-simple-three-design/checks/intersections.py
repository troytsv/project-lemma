"""Test the quartet identity independently on the historical index-ten design."""
from itertools import combinations, combinations_with_replacement

from affine import STARTERS, orbit


def verify_quartets(host, off_diagonal_constant, diagonal_constant):
    blocks = sorted(sum(1 << x for x in b) for b in host)
    columns = [sum(1 << i for i, b in enumerate(blocks) if b >> x & 1) for x in range(16)]
    checked = 0
    for quartet in combinations(range(16), 4):
        q = sum(1 << x for x in quartet)
        layers = [0] * 5
        for i, b in enumerate(blocks):
            layers[(q & b).bit_count()] |= 1 << i
        outside = [x for x in range(16) if x not in quartet]
        for x, y in combinations_with_replacement(outside, 2):
            both = columns[x] & columns[y]
            r, s, _, t, a = [(layer & both).bit_count() for layer in layers]
            expected = diagonal_constant if x == y else off_diagonal_constant
            if 2*r + s != expected + 2*a + t:
                raise ValueError((quartet, x, y, r, s, t, a, expected))
            checked += 1
    return checked


def main():
    host = orbit(STARTERS)
    # Index ten doubles both constants in the index-five identity. This is
    # a positive control with known physical blocks on the same sixteen points.
    assert len(host) == 160
    assert verify_quartets(host, 16, 28) == 1820 * 78
    for constants in ((15,28), (16,27)):
        try:
            verify_quartets(host, *constants)
        except ValueError:
            continue
        raise AssertionError(f"changed constants {constants} passed")
    print("Verified 141,960 physical Gram entries on the index-ten control; both mutations rejected.")


if __name__ == "__main__":
    main()

