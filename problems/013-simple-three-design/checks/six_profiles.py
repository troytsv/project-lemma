"""Classify endpoint intersection counts of two heptads sharing six points.

The retained profiles describe necessary marginal counts. They do not assert
the existence of any full design or physical heptad completion.
"""
from itertools import combinations_with_replacement, product
from math import comb


def moments(hist):
    return tuple(sum(comb(j, r) * n for j, n in enumerate(hist)) for r in range(4))


def profiles():
    results = []
    for k in range(5):
        # Remove the two blocks containing the whole six-set.
        total = (k, 18 - 4*k, 6*k, 60 - 4*k, k)
        assert moments(total) == (78, 198, 180, 60)
        endpoints = []
        for a, b in product(range(k + 1), repeat=2):
            marginal = (a, 6 - 3*a - b, 12 + 3*a + 3*b, 16 - a - 3*b, b)
            if all(0 <= n <= available for n, available in zip(marginal, total)):
                assert moments(marginal)[:3] == (34, 78, 60)
                endpoints.append(marginal)
        for x, y in combinations_with_replacement(endpoints, 2):
            # Each coordinate is a two-subset inclusion-exclusion calculation.
            ranges = [range(max(0, a+b-n), min(a,b)+1) for a,b,n in zip(x,y,total)]
            for both in product(*ranges):
                if moments(both)[:2] == (14,30):
                    results.append((k,x,y,both))
    return results


if __name__ == "__main__":
    actual = profiles()
    both = (0,0,12,2,0)
    assert actual == [
        (3,(0,6,12,16,0),(2,0,18,14,0),both),
        (3,(1,3,15,15,0),(1,3,15,15,0),both),
        (4,(1,2,18,12,1),(2,0,18,14,0),both),
        (4,(2,0,18,14,0),(2,0,18,14,0),both),
    ]
    for row in actual:
        print(*row)
