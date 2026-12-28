"""Finite midpoint accounting only. These compatible maps are synthetic.

No large-width hypothesis, optimal tie orders, or column repairs are tested.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def check():
    p, d = 7, 6
    star, T, regular = range(1, p), (1, 2, 3), range(2, p - 1)
    B = ((1, 0), (0, 1), (1, 1))  # primitive mod 2
    z = ((0, 0), (0, 0)) + B  # tau = id, every phase self-opposite
    E, w = range(len(z)), (Q(1, 3), Q(2, 3))
    rows, labels = list(product(B, T)), list(product(E, T))
    k, n, R = len(rows), len(labels), len(E)
    target = Q(n + 1, 3*n)
    assert (k, n, d, len(regular)) == (9, 15, p-1, p-3)
    assert set(T).isdisjoint({p-x for x in T}) and 2*len(T) == d

    def score(b, a, s):
        t = (Q(s, p) + Q(sum(x*y for x, y in zip(b, z[a])), 2)) % 1
        return 2*min(t, 1-t)

    def key(i, b, a, s):
        t = score(b, a, s)
        return t*t if i == 1 and a < 2 else t

    # The large pool uses comparison credits, including self credit 1/2.
    full, phys = {}, {}
    for i, b in product(range(2), B):
        pool = {(a, s): key(i, b, a, s) for a, s in product(E, star)}
        for (a, s), value in pool.items():
            full[i, b, a, s] = Q(sum((v < value) + (v <= value)
                                     for v in pool.values()), 2*R*d)
        for j in T:
            # The actual row sorts only its own labels, keeping all copies.
            keys = {(a, x): key(i, b, a, j*x % p) for a, x in labels}
            assert Counter(pool.values()) == Counter(list(keys.values())*2)
            order = sorted(labels, key=keys.get)
            for u in labels:
                slots = [q for q, v in enumerate(order) if keys[v] == keys[u]]
                pos = sum(Q(2*q+1, 2*n) for q in slots)/len(slots)
                phys[i, b, j, u] = pos
                assert pos == full[i, b, u[0], j*u[1] % p]

    def observed(u, v, split=False):
        law = ([(i, h, wi*wh) for i, wi in enumerate(w) for h, wh in enumerate(w)]
               if split else [(i, i, wi) for i, wi in enumerate(w)])
        return sum(weight*abs(phys[i,b,j,u]-phys[h,b,j,v])
                   for b, j in rows for i, h, weight in law)/k

    obs = {(u, v): observed(u, v) for u, v in product(labels, repeat=2)}
    assert all(obs[u, u] == 0 for u in labels)
    # Hand grouping: two copies at zero, one other class of dot 0 and two
    # of dot 1 on each b. The 810 denominator includes 30 rank half-slots,
    # nine rows and the weight denominator three. Six off-diagonal zeros.
    assert Counter(810*x for x in obs.values()) == {
        0: 21, 408: 24, 300: 36, 288: 36, 260: 36, 328: 18, 246: 54}
    factor = Q(k, 2*n*n)
    J = factor*sum(abs(x-target) for (u,v), x in obs.items() if u != v)
    assert J == Q(251, 1125)
    assert factor*sum(abs(x-target) for x in obs.values()) == J + factor*n*target
    assert factor*sum(abs(x-target) for (u,v), x in obs.items() if u[1] != v[1]) < J
    assert Q(k, 2*(R*d)**2)*J/factor == J/4 < J
    u, v = (0, 1), (1, 1)
    split = observed(u, v, split=True)
    assert obs[u, v] == 0 < split == Q(22, 405)

    # Full nonzero-product and slope averages, with one shared draw.
    collision = mismatch = 0
    rho = max(abs(x-score(b, a, s)) for (_, b, a, s), x in full.items())
    calmax = varmax = Q(0)
    for a, c in product(E, repeat=2):
        alias = int(z[a] == z[c])-int(a == c)
        collision += alias
        mismatch += 2*alias
        proj = int(a == c) - Q(1, R)
        ind = Q(2*int(z[a] == z[c]), 3)
        grid, raw = {}, {}
        for s, t in product(star, repeat=2):
            grid[s,t] = sum(wi*abs(full[i,b,a,s]-full[i,b,c,t])
                            for i, wi in enumerate(w) for b in B)/len(B)
            raw[s,t] = sum(abs(score(b,a,s)-score(b,c,t)) for b in B)/len(B)
        sq, base = sum(grid.values())/d**2, sum(raw.values())/d**2
        cal = sq - (Q(1, 3)-2*proj/(3*d))
        calmax = max(calmax, abs(cal))
        variation = {}
        for r in star:
            line = sum(grid[s,r*s % p] for s in star)/d
            ref = sum(raw[s,r*s % p] for s in star)/d
            variation[r] = (line-ref)-(sq-base)
            bias = ref-base-ind/d
            assert line-target-Q(2*alias, 3*d) == cal + variation[r] + bias
            for x in T:
                y = r*x % p
                if y in T:
                    assert obs[(a,x), (c,y)] == line
        total = sum(abs(variation[r]) for r in regular)
        varmax = max(varmax, total/(p-3))
        if (a, c) == (0, 1):
            assert sq == Q(136, 405)
            good, bad = total/(p-3), total/(p-1)
            assert good == Q(116, 2835) and (p-3)*bad < total
    assert (mismatch, collision) == (4, 2)
    extra = factor*(Q(len(T)**2*mismatch, 3*d) + Q(len(T)*collision, 3))
    assert extra == Q(2*len(B), 3*R**2) == Q(2, 25)
    allowance = (calmax + 2*varmax + Q(1,d*d)
                 + Q(2,d)*(2*rho + Q(2,d) + Q(1,3*n)))
    bound = Q(k, 2)*allowance + extra
    assert J <= bound
    return dict(m=2, p=p, rows=k, symbols=n, ordered_pairs=n*n, diagonal=n,
                off_diagonal_zeros=6, J=str(J), alias_allowance=str(extra),
                mismatch=mismatch, collision=collision, finite_bound=str(bound),
                shared_alias="0", split_alias=str(split), alias_mean=str(good),
                wrong_mean=str(bad), wrong_full_pool_J=str(J/4))
