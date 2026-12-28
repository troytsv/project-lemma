"""Exact finite controls for the folded level sets, slices and rank error.

Run with Python 3.11 and assertions enabled. The bounded perturbations below
test the hypotheses of the discrepancy lemma, not the production of ranks.
"""
from fractions import Fraction as Q
from itertools import product


def fold(x):
    # Distance to the nearest integer, including half-integer ties.
    return 2 * abs(x - round(x))


def split(p, x, y, s, t):
    h = pow(2, -1, p)
    return ((x+y)/2 + Q(h*(s+t) % p, p), (x-y)/2 + Q(h*(s-t) % p, p))


def flags(u, a, b):
    def inside(x):
        return u < 4*(x % 1) < 2-u
    return (inside(a) and inside(b), inside(-a) and inside(-b))


def layers(v, a, b):
    """Integrate the two level tests across the only possible kink."""
    if b < a:
        return -layers(v, b, a)
    cuts = [a] + ([-v] if a < -v < b else []) + [b]
    total = Q(0)
    for lo, hi in zip(cuts, cuts[1:]):
        w = (lo+hi)/2
        slope = 2*(v > -w)-1 if w <= 0 else 1-2*(-v > w)
        total += slope*(hi-lo)
    assert total == abs(v+b)-abs(v+a)
    return total


def sign(x):
    return int(x > 0) - int(x < 0)


def variation(row):
    return sum(abs(a-b) for a, b in zip(row, row[1:]+row[:1]))


def sample(p, x, y):
    field = range(p)
    ell, d = Q(1, 24), Q(1, 48)
    radius = 2*(ell+d)
    K = 2*(ell*radius+2*d)
    U = [fold(x+Q(s, p)) for s in field]
    V = [fold(y+Q(t, p)) for t in field]
    assert max(variation(U), variation(V)) <= 2

    # Two distinct ell-Lipschitz profiles on [0,1]. No regularity of z,w.
    def F(u):
        return ell*(u-Q(1, 3))

    def G(u):
        return ell*(Q(1, 2)-abs(u-Q(1, 3)))

    z = [d*(-1)**s for s in field]
    w = [d*((t*t+2*t+3) % 5 - 2)/2 for t in field]
    assert max(map(abs, z+w)) <= d
    X = [U[s]-F(U[s])+z[s] for s in field]
    Y = [V[t]-G(V[t])+w[t] for t in field]
    c = [G(u)-F(u) for u in U]
    assert variation(c) <= 4*ell

    errors, widths, slices = {}, {}, {}
    for s, t in product(field, repeat=2):
        v = U[s]-V[t]
        a, b = split(p, x, y, s, t)
        assert v == fold(a+b)-fold(a-b)
        assert abs(v) == min(fold(x+y+Q(s+t, p)), fold(x-y+Q(s-t, p)))
        for u in (Q(0), Q(1, 4*p), abs(v)):
            assert sum(flags(u, a, b)) == int(v > u)
            assert sum(flags(u, a, -b)) == int(-v > u)

        # Rebuild the variable shift from suffix increments at fixed v.
        if v not in slices:
            prefix = [layers(v, Q(0), c[0])]
            for lo, hi in zip(c, c[1:]):
                prefix.append(prefix[-1] + layers(v, lo, hi))
            slices[v] = prefix
        shifted = slices[v][s]
        assert shifted == abs(v+c[s])-abs(v)
        model = shifted + sign(v)*(G(V[t])-G(U[s])+z[s]-w[t])
        direct = abs(X[s]-Y[t])-abs(v)
        assert abs(direct) <= radius
        errors[s, t] = direct-model
        widths[s, t] = abs(v)
        assert abs(errors[s, t]) <= K*(abs(v) <= radius)

    independent = sum(errors.values())/(p*p)
    for u in (Q(0), Q(1, 4*p), radius):
        assert sum(v <= u for v in widths.values()) <= 4*p*(p*u+1)
    for r in range(2, p-1):
        line = [(s, r*s % p) for s in field]
        for u in (Q(0), Q(1, 4*p), radius):
            assert sum(widths[k] <= u for k in line) <= 8*(p*u+1)
        assert abs(sum(errors[k] for k in line)/p-independent) <= 12*K*(radius+Q(1, p))
    return len(errors), sum(v == 0 for v in widths.values()), sum(e != 0 for e in errors.values())


def mutations():
    # The ordinary lifts work when chosen consistently. Reducing s+t
    # and s-t independently *before* ordinary halving loses their parity.
    p, s, t = 5, 1, 2
    zero = Q(0)
    v = fold(Q(s, p))-fold(Q(t, p))
    for a, b in (split(p, zero, zero, s, t), (Q(s+t, 2*p), Q(s-t, 2*p))):
        assert fold(a+b)-fold(a-b) == v == Q(-2, 5)
    a, b = Q((s+t) % p, 2*p), Q((s-t) % p, 2*p)
    assert fold(a+b)-fold(a-b) == -v
    a, b = split(p, zero, zero, t, s)
    assert flags(zero, a, b) == (False, True)
    assert flags(-v, a, b) == (False, False)
    assert all(-v <= 4*(q % 1) <= 2+v for q in (-a, -b))
    assert not any(flags(zero, *split(p, zero, zero, 1, 1)))
    assert layers(zero, Q(-1), Q(1)) == 0  # unsplit midpoint gives -2
    print("REJECT reduced ordinary halves (+2/5 vs -2/5), missing reflected branch, closed ties")

    # ell=0, z=d at s=1 only, w=0. Without the rough price the model
    # bound would be zero. Even a small spike disproves that statement.
    d = Q(1, 40)
    scores = [fold(Q(j, p)) for j in range(p)]
    model = {(i, j): d*(i == 1)*sign(scores[i]-scores[j])
             for i, j in product(range(p), repeat=2)}
    mu = sum(model.values())/(p*p)
    total = sum(abs(sum(model[i, r*i % p] for i in range(p))/p-mu) for r in (2, 3))
    assert total == 8*d/25 > 0
    # Square the stated rough bound to avoid a floating-point square root.
    levels = p.bit_length()+1
    assert total**2 <= 4*(1+100*levels**2)**2*(p-3)*d**2
    assert abs(v+d)-abs(v) == model[s, t] != 0 and abs(v) > 2*d
    # Increasing the allowed spike on both sides can force a crossing.
    d = Q(1, 4)
    err = abs(v+2*d)-abs(v)-sign(v)*2*d
    assert 0 < abs(v) < 2*d and err == Q(1, 5) <= 4*d
    print("REJECT zero rough price (model total", total, "), zero rough strip (error", err, ")")

    p, x = 17, Q(1, 3)
    hits = [sum(fold(x+Q(i, p)) == fold(-x+Q(r*i, p)) for i in range(p))
            for r in (2, p-1)]
    assert hits == [1, 17] and hits[0] <= 8 < hits[1]
    print("REJECT exceptional slope at width zero, p=17, r=2 vs -1", hits)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    phases = [(Q(0), Q(0)), (Q(1, 2), Q(0)), (Q(7, 6), Q(-2, 3)),
              (Q(17, 12), Q(-5, 12))]
    results = [sample(p, x, y) for p in (5, 7, 11, 17) for x, y in phases]
    counts = tuple(map(sum, zip(*results)))
    assert 0 < counts[1] < counts[0] and 0 < counts[2] < counts[0]
    print("PASS geometry, slices and rank residuals (points, ties, nonzero errors)", counts)
    mutations()
