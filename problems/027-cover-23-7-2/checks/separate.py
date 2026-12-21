"""Generate exact separating inequalities. Proposals are checked separately in Python and Lean."""
from itertools import combinations
from math import gcd
import json


def relax(M, n):
    # Check each candidate against the individual residual mass in each low row.
    loads = [7 - x.bit_count() for x in M]
    fees = [sum(b for b, c in zip(loads, M) if c & (1 << i)) - (23 - n) for i in range(n)]
    assert 0 <= min(fees) <= max(fees) <= 2
    zero = sum(1 << i for i, x in enumerate(fees) if x == 0)
    one = sum(1 << i for i, x in enumerate(fees) if x == 1)
    def ok(p):
        used = double = triple = 0
        for j in p:
            if M[j] & (used & zero | double & one | triple):
                return False
            triple |= M[j] & double
            double |= M[j] & used
            used |= M[j]
        return used == (1 << n) - 1
    return [p for k in range(5, n - 4) for p in combinations([i for i, b in enumerate(loads) if b], k)
            if ok(p)], loads


def price(cand, slots, h):
    # Phase I, determinant-scaled inverse. The integer price returned is verified separately.
    b = [h] + slots
    vectors = [(0,) + tuple(i + 1 for i in p) for p in cand]
    n = len(b)
    base = list(range(-n, 0))
    inv = [[int(i == j) for j in range(n)] for i in range(n)]
    den = 1
    seen = set()
    bland = False
    for step in range(1000):
        rhs = [sum(v * y for v, y in zip(r, b)) for r in inv]
        assert min(rhs) >= 0 and den > 0
        pi = [sum(c[j] for i, c in zip(base, inv) if i < 0) for j in range(n)]
        if sum(x * y for x, y in zip(pi, b)) == 0:
            return None, [(col, x, den) for col, x in zip(base, rhs) if x], step
        if tuple(base) in seen:
            bland = True
        seen.add(tuple(base))
        best = 0
        for j, t in enumerate(vectors):
            v = sum(pi[k] for k in t)
            if v > best:
                best = v
                enter = j
                if bland:
                    break
        if best == 0:
            g = gcd(*pi)
            cert = [v // g for v in pi]
            assert sum(v * z for v, z in zip(b, cert)) > 0
            assert all(cert[0] + sum(cert[j + 1] for j in p) <= 0 for p in cand)
            return cert, [], step
        q = [sum(r[k] for k in vectors[enter]) for r in inv]
        leaving = None
        for i, v in enumerate(q):
            if v <= 0:
                continue
            if leaving is None or (rhs[i] * q[leaving], base[i]) < (rhs[leaving] * v, base[leaving]):
                leaving = i
        piv = q[leaving]
        row = inv[leaving]
        for i in range(n):
            if i != leaving:
                inv[i] = [(x * piv - y * q[i]) // den for x, y in zip(inv[i], row)]
        base[leaving] = enter
        den = piv
    raise RuntimeError("simplex cap")


def eliminate(c, b, h):
    steps = []
    while True:
        cert, m, step = price(c, b, h)
        if cert:
            return steps, cert
        for j, a, d in sorted(m, key=lambda r: -r[1]):
            x = c[j]
            group = [p for p in c if set(p).intersection(x)]
            cert, sol, u = price(group, [a - (j in x) for j, a in enumerate(b)], h - 1)
            if cert:
                steps.append((x, cert))
                c = c[:j] + c[j + 1:]
                break
        else:
            return steps, None


def prove(L):
    for n, T in L:
        if n < 10:
            continue
        if n >= 14:
            assert not T
            break
        for M in T:
            cand, b = relax(M, n)
            steps, cert = eliminate(cand, b, 23 - n)
            assert cert
            yield [n, M, steps, cert]


def emit(L):
    return ''.join(json.dumps(r, separators=(',', ':')) + '\n' for r in prove(L))
