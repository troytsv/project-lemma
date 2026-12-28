"""Exact m=1, p=7 layout control. Profiles are test maps, without calibration."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd, prod

if not __debug__:
    raise RuntimeError("enable assertions")

m, p, C = 1, 7, 3
T = (6, 2, 4)
star = range(1, p)
E = range(C)
tau = (2, 1, 0)
z = ((0, 0),) * C
L = [b for b in product(range(m), repeat=2) if gcd(*b, m) == 1]
assert L == [(0, 0)] and set(T).isdisjoint({p-x for x in T})
assert sorted((*T, *(p-x for x in T))) == list(star)
assert all(tau[tau[a]] == a and z[tau[a]] == z[a] for a in E)
rows = list(product(L, reversed(T)))
symbols = [(a, x) for x in T for a in (2, 1, 0)]
k, n = len(rows), len(symbols)
assert (k, n) == (3, 9)
unordered = list(combinations(range(n), 2))
ordered = list(permutations(range(n), 2))
U = sum(z[a] == z[b] for a, b in permutations(E, 2))
price = F(len(L)*U, 3*C*C)
center = (1-F(1, p-1))*price
assert (U, price, center) == (6, F(2, 9), F(5, 27))
assert price != F(len(L)*(C-len(set(z))), 3*C*C)

# The supported profile index includes a bit. Each profile still gets
# both choices of a second, independent coin to order all its ties.
draws = list(product(E, (False, True)))
mu = {(1, False): F(1, 3), (1, True): F(2, 3)}
outcomes = {(i, bit): w/2 for i, w in mu.items() for bit in (False, True)}
assert sum(outcomes.values()) == 1


def key(i, a, s):
    # At modulus 1 the dot product phase is always zero.
    u = F(2*min(s % p, -s % p), p)
    return (u + (a == 1))/2 if i == (1, True) else u


def midpoint(pool, y):
    return F(2*sum(u < y for u in pool) + pool.count(y), 2*len(pool))


def respects(keys, pos):
    return all(keys[x] >= keys[y] or pos[x] < pos[y] for x, y in ordered)


pool = {i: [key(i, a, s) for a in E for s in star] for i in draws}
full = {(i, a, s): midpoint(pool[i], key(i, a, s))
        for i in draws for a in E for s in star}
assert all(key(i, tau[a], p-s) == key(i, a, s) for i, a, s in full)
assert max(v.count(y) for v in pool.values() for y in v) == 2*C
ref = {(a, s): sum(full[i, a, s] for i in mu)/2 for a in E for s in star}
A = (p-1)*max(abs(y-ref[a, s]) for (i, a, s), y in full.items())
D = C*A/2 + F(C-1, 2)
assert (A, D) == (F(5, 3), F(7, 2))

keys, M, P = {}, {}, {}
for r, (_, j) in enumerate(rows):
    for i in draws:
        v = keys[r, i] = [key(i, a, j*x) for a, x in symbols]
        M[r, i] = [midpoint(v, u) for u in v]
        for bit in (False, True):
            order = sorted(range(n), key=lambda h: (v[h], -h if bit else h))
            pos = P[r, (i, bit)] = [order.index(h) for h in range(n)]
            assert sorted(pos) == list(range(n)) and respects(v, pos)
        for h, (a, x) in enumerate(symbols):
            s = j*x % p
            assert 2*v.count(v[h]) == pool[i].count(v[h])
            assert M[r, i][h] == full[i, a, s]
            slots = [P[r, (i, bit)][h] + F(1, 2) for bit in (False, True)]
            assert sum(slots)/2 == n*M[r, i][h]
            assert all(abs(slot-n*ref[a, s]) <= D for slot in slots)
assert any(not respects(keys[r, (i[0], bit)], P[r, (i, bit)])
           for r in range(k) for i, bit in outcomes)


def midpoint_bill(law):
    def gap(x, y):
        return sum(w*abs(M[r, i][x]-M[r, j][y])
                   for r in range(k) for i, j, w in law)/k
    return F(k, 2*n*n)*sum(abs(gap(x, y)-F(n+1, 3*n)) for x, y in ordered)


J = midpoint_bill([(i, i, w) for i, w in mu.items()])
bad = midpoint_bill([(i, j, u*v) for i, u in mu.items() for j, v in mu.items()])
assert (n**3*J, n**3*bad) == (90, F(200, 3))
assert abs(J-price) == F(8, 81)


def dist(pos, pair):
    x, y = pair
    return abs(pos[x]-pos[y])


target = F(k*(n+1), 3)
mid = {e: n*sum(w*dist(M[r, i], e) for r in range(k) for i, w in mu.items())
       for e in unordered}
assert sum(abs(h-target) for h in mid.values()) == n**3*J
means = {(r, e): sum(w*dist(P[r, o], e) for o, w in outcomes.items())
         for r in range(k) for e in unordered}
avg = {e: sum(means[r, e] for r in range(k)) for e in unordered}
tie = sum(abs(avg[e]-mid[e]) for e in unordered)
assert tie == 18 <= F(k*n*C*C, 2)

scores = []
for omega in product(outcomes, repeat=k):
    assert all(mu.get(i, 0) > 0 for i, bit in omega)
    layout = [P[r, o] for r, o in enumerate(omega)]
    assert all(respects(keys[r, i], layout[r]) for r, (i, bit) in enumerate(omega))
    totals = {e: sum(dist(row, e) for row in layout) for e in unordered}
    raw = sum(abs(h-target) for h in totals.values())
    weight = prod(outcomes[o] for o in omega)
    scores.append((raw, omega, weight, totals))
assert len(scores) == 64 and sum(s[2] for s in scores) == 1
for e in unordered:
    variance = sum(w*(d[e]-avg[e])**2 for _, _, w, d in scores)
    row_sum = sum(w*(dist(P[r, o], e)-means[r, e])**2
                  for r in range(k) for o, w in outcomes.items())
    assert variance == row_sum <= 4*k*D**2
best, witness, _, _ = min(scores)
mean_raw = sum(raw*w for raw, _, w, _ in scores)
fluct = sum(w*sum(abs(d[e]-avg[e]) for e in unordered) for _, _, w, d in scores)
assert best <= mean_raw <= n**3*J + tie + fluct
assert fluct**2 <= 4*D**2*k*comb(n, 2)**2
print(f"m1p7 C3 U={U} alias={price} center={center} J={J} product={bad}")
print(f"A={A} D={D} tie={tie} mean_fluct={fluct} mean_raw={mean_raw} min_raw={best}")
print("supported ordered witness", witness, [P[r, o] for r, o in enumerate(witness)])
