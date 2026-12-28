"""Independent finite controls for the field discrepancy bound. Integers and rationals only.

Run under ordinary Python 3.11 with assertions enabled. No asymptotic or
Latin-existence claim. The actual ranks below use h=0, before calibration.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate, product
from math import gcd, isqrt


def reduce_root(v):
    # v[k] is the coefficient of exp(2 pi i k/p). Eliminate the last
    # power with Phi_p. The output gives exact equality for prime p.
    return tuple(x-v[-1] for x in v[:-1])


def field(p):
    F, slopes = range(p), range(1, p)
    good = [r for r in slopes if r not in (1, p-1)]
    assert len(good) == max(0, p-3)
    constant = [(1, 0)] * p
    flip = [(-1 if x == 0 else 1, 0) for x in F]
    weights = [constant, flip, [(int(x == 0), 0) for x in F],
               [(x-2, x*x+1) for x in F], [(0, 0)] * p]
    zero = (0,) * (p-1)
    resonances = 0
    for i, j in product(F, repeat=2):
        for z in weights:
            # Arbitrary samples include signed, complex, sparse and zero.
            def tally(points, slot):
                v = [0]*p
                for s, t in points:
                    w, phase = z[(s, t)[slot]]
                    v[(i*s+j*t+phase) % p] += w
                return v

            for slot in (0, 1):
                prod = tally(product(F, repeat=2), slot)
                # For weights on t, parametrize by t and use inverse slope.
                a, b = (i, j) if slot == 0 else (j, i)
                total_square = [0]*p
                frequencies = set()
                for u in F:  # includes one auxiliary frequency u=0
                    freq = (a+u*b) % p
                    frequencies.add(freq)
                    h = [0]*p
                    for x, (w, phase) in enumerate(z):
                        h[(freq*x+phase) % p] += w
                    for x, y in product(F, repeat=2):
                        total_square[(x-y) % p] += h[x]*h[y]
                    if u == 0:
                        continue
                    r = u if slot == 0 else pow(u, -1, p)
                    line = tally(((s, r*s % p) for s in F), slot)
                    assert line == h
                    delta = reduce_root([p*x-y for x, y in zip(line, prod)])
                    if not b:
                        assert delta == zero
                    else:
                        assert reduce_root(prod) == zero
                    if z is constant:
                        hit = (i, j) != (0, 0) and (i+r*j) % p == 0
                        assert delta == (p*p*hit,) + zero[1:]
                        resonances += int(hit and slot == 0)
                    if z is flip and a == 0 and b == 1:
                        assert delta == (-2*p,) + zero[1:]
                if b:
                    assert len(frequencies) == p
                    # Parseval exactly, with unnormalized line sums. Dropping
                    # u=0 and Cauchy give the mean bound ||z||_inf/sqrt(p-1).
                    energy = p*sum(w*w for w, _ in z)
                    assert reduce_root(total_square) == (energy,) + zero[1:]
                    assert energy <= p*p*max(w*w for w, _ in z)
        assert sum((i+r*j) % p == 0 for r in slopes) <= 1 or (i, j) == (0, 0)
    assert resonances == (p-1)**2
    if good:
        # Pure mode (-2,1) attains both denominators. Omitting the cost of
        # excluding +/-1 fails. At p=2,3 there is no restricted mean.
        hits = [r for r in good if (r-2) % p == 0]
        assert hits == [2] and Q(1, len(good)) > Q(1, p-1)
        assert Q(2, p)**2 <= Q(1, p-1) < Q(2, p)
    # Multimode fixture g=1[t=c*s]. Its p Fourier coefficients on
    # i+c*j=0 are 1/p and all others vanish, giving norm exactly one.
    c = 1 if p == 2 else 2
    for i, j in product(F, repeat=2):
        v = [0]*p
        for s in F:
            v[(-i*s-j*c*s) % p] += 1
        assert reduce_root(v) == (p*int((i+c*j) % p == 0),) + zero[1:]
    for z in ([1]*p, [x*x-2 for x in F], [int(x == 0) for x in F]):
        for slot in (0, 1):
            def value(s, t):
                return z[(s, t)[slot]] if t == c*s % p else 0
            mu = Q(sum(value(s, t) for s, t in product(F, repeat=2)), p*p)
            errors = {r: abs(Q(sum(value(s, r*s % p) for s in F), p)-mu)
                      for r in slopes}
            assert sum(errors.values())**2 <= (p-1)*max(w*w for w in z)
            if z == [1]*p:
                assert sum(errors.values()) == Q(p-1, p)
    print("field", p, "pure resonances", resonances, "restricted slopes", good)


def total_distance(A, B):
    """Ordered independent total, splitting at each actual score."""
    b = sorted(B)
    pref = list(accumulate(b, initial=0))
    return sum((2*k-len(b))*x + pref[-1]-2*pref[k]
               for x in A for k in (bisect_right(b, x),))


def phase(m, p):
    # m=1 is the smallest test. m=2 uses the original four symmetric
    # tents with J=2. At p=2213, epsilon=1/48 keeps every slope in [1/2,2].
    assert (m, p) in ((1, 5), (2, 2213))
    assert all(p % q for q in range(2, isqrt(p)+1))
    d = p-1
    T = list(range(1, p, 2))
    assert sorted(T + [p-x for x in T]) == list(range(1, p))
    H = list(product(range(m), repeat=2))
    b = (1 % m, 0)
    assert gcd(*b, m) == 1
    n = len(H)*len(T)
    if m == 2:
        assert isqrt(d-1)+1 == 48

    # Knot k/16. Projecting the active tent peak 2 into sum-zero
    # coordinates gives 3/2 on its own class and -1/2 on the others.
    def cdf(a, k):
        h = min(k, 16-k)
        correction = (4*int(a == h//2)-1) if h % 2 and m == 2 else 0
        return 6*k + correction  # units 1/96

    keys, raw = [], []
    for a, (v, _) in enumerate(H):
        knots = [cdf(a, k) for k in range(17)]
        assert knots[0] == 0 and knots[-1] == 96
        assert all(3 <= y-x <= 12 for x, y in zip(knots, knots[1:]))
        row, basic = [], []
        for s in range(p):
            x = (2*s+v*p) % (2*p)
            u = min(x, 2*p-x)  # basic f in units 1/p
            k = min(15, bisect_right(knots, Q(96*u, p))-1)
            step = knots[k+1]-knots[k]
            rem = 96*u-p*knots[k]
            assert 0 <= rem <= p*step
            row.append((k+Q(rem, p*step))/16)
            basic.append(u*2*n)
        keys.append(row)
        raw.append(basic)
    # Count ties on the real label set H x T in two actual rows, then
    # verify the factor of two on the full punctured field.
    physical = Counter(keys[a][x] for a in range(len(H)) for x in T)
    assert physical == Counter(keys[a][3*x % p] for a in range(len(H)) for x in T)
    assert physical + physical == Counter(key for row in keys for key in row[1:])
    mid, count = {}, 0
    for key, size in sorted(physical.items()):
        mid[key] = p*(2*count+size)
        count += size
    assert count == n
    # All distances now have denominator D. At the two possible origin
    # scores, 0 and 1, G vanishes, so xi(0)=0 means M(0)=u(0).
    D = 2*n*p
    if m == 2:
        assert max(physical.values()) >= 2
        assert any(keys[0][s] != Q(raw[0][s], D) for s in T)
    ranked = [[basic[0]] + [mid[x] for x in row[1:]]
              for basic, row in zip(raw, keys)]
    A, B, U, V = ranked[0], ranked[-1], raw[0], raw[-1]
    for seq in (A, B, U, V):
        assert seq[1:] == seq[:0:-1]  # these classes are self-opposite
    K = sum(max(abs(x-y) for x, y in zip(C, E)) for C, E in ((A, U), (B, V)))
    assert K > 0
    P = total_distance(A, B)-total_distance(U, V)
    P0 = total_distance(A[1:], B[1:])-total_distance(U[1:], V[1:])
    change = lambda s, t: abs(A[s]-B[t])-abs(U[s]-V[t])
    assert P-P0 == sum(change(s, 0)+change(0, s) for s in range(1, p)) + change(0, 0)
    # Signs halve both loops. Sum every slope independently of the
    # product computation, allowing the exceptional slopes only as controls.
    summed = 0
    regular = []
    for r in T:
        line = 2*sum(abs(A[s]-B[t])-abs(U[s]-V[t]) for s in T for t in (r*s % p,))
        summed += 2*line
        punctured = Q(d*line-P0, d*d*D)
        complete = Q(p*(line+change(0, 0))-P, p*p*D)
        assert abs(punctured-complete) <= Q(2*K*(3*p-1), p*p*D)
        if r != 1:
            regular.append(abs(punctured))
        if m == 1 and r == 3:
            assert punctured == Q(1, 20) and complete == Q(2, 25)
    assert summed == P0 and 2*len(regular) == p-3
    # Zero-width strip for a single folded class. Exceptional slopes
    # cannot be retained even here. Two different signs give the same tie.
    assert [sum(U[s] == U[r*s % p] for s in range(p))
            for r in (1, 2, p-1)] == [p, 1, p]
    print("phase", (m, p), "labels", n, "regular slopes", p-3,
          "mean abs change discrepancy", sum(regular)/len(regular))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for prime in (2, 3, 5, 7):
        field(prime)
    print("REJECT weighted pure rate at p=5: 2/5 > 1/4, PASS weighted rate 1/2")
    phase(1, 5)
    phase(2, 2213)
    print("REJECT axes ignored at (1,5), r=3: 1/20 vs 2/25")
