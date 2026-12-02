"""Check the effective density, degree margins and replication reduction with exact integers and fractions."""

from fractions import Fraction
from itertools import count


EXCEPTIONAL = {1, 2, 6, 7, 11, 14, 15, 18, 19}
DENSITY = Fraction(1171, 357)
LEAST_TEST_CAPACITY = 7


def maximal_floor(capacity):
    return 23 * capacity // 7


def verify_capacity_cutoff():
    # All possible density violations have k < 51 * 6 / 2 = 153.
    by_density = {
        k for k in range(LEAST_TEST_CAPACITY, 153)
        if k % 21 in EXCEPTIONAL and Fraction(maximal_floor(k), k) < DENSITY
    }
    by_residue = set()
    tail = {}
    for r in sorted(EXCEPTIONAL):
        remainder = (2 * r) % 7
        for k in count(r, 21):
            if k < LEAST_TEST_CAPACITY:
                continue
            if 2 * k >= 51 * remainder:
                tail[r] = k
                assert Fraction(maximal_floor(k), k) >= DENSITY
                break
            by_residue.add(k)
    assert by_density == by_residue
    assert len(by_density) == 18
    assert max(by_density) == 111
    assert 111 % 21 in EXCEPTIONAL
    assert Fraction(maximal_floor(111), 111) < DENSITY
    assert Fraction(maximal_floor(112), 112) >= DENSITY

    # Agreement between direct floor multiplication and the carry criterion.
    successors = {}
    for k in sorted(by_density):
        exact = {t * k for t in range(1, 153 // k + 1)
                 if t * k in by_density and t * maximal_floor(k) == maximal_floor(t * k)}
        carry = {t * k for t in range(1, 153 // k + 1)
                 if t * k in by_density and t * (23 * k % 7) < 7}
        assert exact == carry
        successors[k] = exact
    maximal = tuple(k for k in successors if successors[k] == {k})
    assert maximal == (15, 19, 23, 27, 36, 40, 44, 48, 61, 65, 69, 86, 90, 111)
    discarded = {k: max(v) for k, v in successors.items() if k not in maximal}
    assert discarded == {11: 44, 18: 90, 22: 44, 43: 86}
    assert all(v in maximal for v in discarded.values())
    assert 60 not in successors[15]
    return by_density, tail, maximal, discarded


def check_incidence_margins():
    cap, mass = 4284, 14052
    four = Fraction(4 * cap - mass, 3)
    five = Fraction(5 * cap - mass, 4)
    excess = 14 * cap - 4 * mass
    minimum = 5 * four - cap
    high = minimum + mass - 11 * four
    delta = excess - high
    assert (four, five, excess, minimum, high, delta) == (1028, 1842, 3768, 856, 3600, 168)
    assert Fraction(mass, cap) == DENSITY
    assert mass - excess > 10 * four
    # Degree floors come from supplying the physical load using the maximum
    # allowed edge weights. Both heavy quints present still require one four.
    for heavy in range(3):
        for light in range(2):
            low_mass = cap - delta - heavy * five - light * 3 * delta
            degree = max(1, -(-low_mass // four))
            assert degree >= 5 - 2 * heavy - light
    assert 5 * 14 - 2 * 10 - 5 > 4 * 11
    assert 3 * delta < cap - excess
    # Two center fours leave too little deficit for a repeated intersection.
    off_center = cap - (mass - 12 * four) - 2 * four
    assert off_center == 512 and 2 * off_center < four
    assert 5 * 5 - 2 * 3 - 10 == 9 > 4 * (5 // 2)


if __name__ == "__main__":
    check_incidence_margins()
    candidates, first_good, maximal, discarded = verify_capacity_cutoff()
    print(f"Density violations: {sorted(candidates)}")
    print(f"First capacity passing the density cutoff in each residue: {first_good}")
    print(f"Maximal tests: {list(maximal)}")
    print(f"Discarded capacities and checked replications: {discarded}")
