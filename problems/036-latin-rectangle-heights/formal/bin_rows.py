"""Check the four assignment quantities, then test the need for sparsity."""
from itertools import product
from math import isqrt


def need(test):
    if not test:
        raise ValueError("bin control failed")


def literal(n, goal):
    # Tiny bin geometry only. The large-width existence theorem is checked separately.
    w = 4
    positions = [list(range(n)), [(x+11) % n for x in range(n)]]
    last = n // w - 1
    start = list(range(0, last*w+1, w)) + [n]
    sizes = [b-a for a, b in zip(start, start[1:])]
    centers2 = [a+b-1 for a, b in zip(start, start[1:])]
    total = diagonal = maximum = 0
    for cuts in product(range(2*w), repeat=2):
        assigned, shifts2 = [], []
        for row, u in zip(positions, cuts, strict=True):
            # Exchange equal pieces across ordinary internal boundaries.
            bins = [i for i, size in enumerate(sizes) for _ in range(size)]
            delta = max(w-u, 0)//2
            for boundary in start[1:-2]:
                bins[boundary-delta:boundary+delta] = (
                    bins[boundary:boundary+delta] + bins[boundary-delta:boundary])
            where = [bins[p] for p in row]
            need([where.count(i) for i in range(last+1)] == sizes)
            assigned.append(where)
            changes = [centers2[bins[p]]-2*p for p in row]
            maximum = max(maximum, max(map(abs, changes)))
            need(maximum <= 4*w)
            shifts2.append(changes)
        for column in zip(*assigned, strict=True):
            need(all(column.count(i) <= sizes[i] for i in range(last+1)))
        for x, y in product(range(n), repeat=2):
            amount = abs(sum((-1 if r[x] < r[y] else 1)*ds[x]
                             for r, ds in zip(positions, shifts2, strict=True)))
            total += amount
            if x == y:
                diagonal += amount
    need((total, diagonal, maximum) == goal and diagonal != 0)
    print("bin geometry", n, "sum twice bills", total, "diagonal", diagonal, "max twice movement", maximum)


def boundary():
    # Arithmetic certificate, without enumerating the large arrays.
    q, s = 2, 2**24 + 1
    n = s * (s-1)
    w = 2**18 * q**2 * s
    k = 4*w
    need(isqrt(n)+1 == s and n == 16*w and q*k <= (q-1)*(n-1))
    # Identity in every row violates the window test at symbol 0 in [0,1).
    need(k*(n-1) > k + 1300*s*(n-1))
    # Even arbitrary assignments with movement at most 2w can send symbol 0
    # only to the first two bins. Their total capacity is too small.
    centers2 = [(2*t+1)*w-1 for t in range(16)]
    need(sum(w for c in centers2 if c <= 4*w) == 2*w < k)
    # With the same k,n use positions (x+4i) mod n. Each symbol visits its
    # full residue class mod 4. A window of length L meets it at most L/4+1
    # times. At u=w the ordinary bins themselves have w/4 occurrences per
    # symbol and movements below w/2, giving the crude bill upper bound.
    need(n == 4*k and w % 4 == 0 and 1 <= 1300*s and 4*k >= n-1)
    need(k*n*n*w <= 2*(4*n*n*s*w+24*k*n*w*w))
    print("PASS sparse cyclic neighbor and repeated-row capacity obstruction")


if __name__ == "__main__":
    literal(24, (123992, 4896, 7))
    literal(26, (165808, 6000, 7))
    boundary()
