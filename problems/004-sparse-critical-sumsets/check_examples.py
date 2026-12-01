"""Finite independent controls for the analytic proof. Uses exact integer arithmetic."""
from collections import Counter
from itertools import combinations, product
from math import isqrt
from random import Random


def reflections(points, modulus=None):
    raw = {2*b-c for b, c in product(points, repeat=2)}
    return raw if modulus is None else {a % modulus for a in raw}


def free(points, modulus=None):
    for c, a in combinations(points, 2):
        for b in points:
            if (a+c == 2*b if modulus is None else (a+c-2*b) % modulus == 0):
                return False
    return True


def check_rectification(points, p):
    anchor = points[0]
    differences = [(b-anchor) % p for b in points[1:]]
    seen = {}
    for t in range(p):
        residues = [t*d % p for d in differences]
        box = tuple(6*z//p for z in residues)
        if box in seen:
            u, old = seen[box]
            lift = [0] + [z-y for z, y in zip(residues, old)]
            assert len(set(lift)) == len(points)
            assert all(6*abs(x)<p for x in lift)
            assert free(lift)
            ordinary = reflections(lift)
            modular = {(t-u)*(v-anchor) % p for v in reflections(points,p)}
            assert len(ordinary) >= 3*len(points)
            assert len(ordinary) == len(modular) and {z % p for z in ordinary} == modular
            return
        seen[box] = t, residues
    raise AssertionError("No box collision at a prime above the certified threshold")


def main():
    counts = Counter()
    minima = {}
    for size in range(5, 9):
        for tail in combinations(range(1,19), size-1):
            points = (0, *tail)
            if free(points):
                n = len(reflections(points))
                assert n >= 3*size
                counts[size] += 1
                minima[size] = min(minima.get(size,n),n)
    assert dict(counts) == {5:1392,6:1557,7:752,8:123}
    assert minima == {5:19,6:26,7:33,8:40}
    rng = Random(4004)
    for size in (5,6,7):
        p = 6**(size-1)+1
        while any(p%d == 0 for d in range(2,isqrt(p)+1)):
            p += 1
        checked = 0
        while checked < 8:
            points = rng.sample(range(p),size)
            if free(points,p):
                check_rectification(points,p)
                checked += 1
        print(f"PASS {checked} explicit modular-to-integer lifts at size {size}, prime {p}")
    # Consecutive integers demonstrate why progression-freeness matters.
    assert not free(range(5)) and len(reflections(range(5))) == 13
    print(f"PASS {sum(counts.values())} integer sets, minima {minima}, and progression control")


if __name__ == "__main__":
    main()
