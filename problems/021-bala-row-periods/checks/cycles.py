"""Independent bounded checks for the Bala rows, n starts at 1. """
from time import process_time_ns

start = process_time_ns()
from math import lcm, prod
if not __debug__:
    raise RuntimeError('Assertions required')


def literal(n, c, t, m):
    # Evaluate every summand in isolation. No previous rows or iterative weights.
    return sum(pow(c, k + t * k * (k - 1) // 2, m)
               * prod(pow(c, t*j, m) - 1 for j in range(k+1, n))
               for k in range(n)) % m


def witness(c, t, m):
    b = pow(c, t, m)
    a, x, w = 1 % m, b, c % m
    seen, rows = {}, []
    while (a, x, w) not in seen:
        seen[a, x, w] = len(rows)
        rows.append(a)
        a, x, w = ((x - 1)*a + w) % m, x*b % m, c*x*w % m
    i = seen[a, x, w]
    cycle = rows[i:]
    # Minimum nontrivial rotation fixing this finite word. The word length
    # always qualifies. Any eventual output period must fix this rotation.
    d = next(k for k in range(1, len(cycle)+1) if cycle[k:] + cycle[:k] == cycle)
    # Every admissible shift is a multiple of d, so there is one backwards
    # extension. Stop just after the last mismatch.
    s = i
    while s and rows[s-1] == rows[s-1+d]:
        s -= 1
    return rows, i, len(cycle), s, d


def split(m):
    p = 2
    while m > 1:
        if p*p > m:
            yield m, m
            break
        q = 1
        while m % p == 0:
            q *= p
            m //= p
        if q > 1:
            yield p, q
        p += 1


def order(x, q):
    return next(k for k in range(1, q+1) if pow(x, k, q) == 1)


def local(c, t, p, q):
    b = pow(c, t, q)
    if c % p:
        r = order(b, q)
        u = r * order(pow(c, r, q)*pow(b, r*(r-1)//2, q), q)
        if b == q-1 and (c*c-2*c+2) % q == 0:
            return (0, order(c-2, q), 'cancel', u)
        return (0, u, 'unit', r)
    h = next(k for k in range(1, q.bit_length()+1) if pow(c, k, q) == 0)
    if t == 1:
        s = h-1 if (2*c) % q else 0
    elif t == 2:
        s = 0 if h == 1 else 1 if h <= 5 else (h-1)//2
    else:
        def f(n):
            return 1 if n == 1 else t+2 if n == 2 else t*n
        s = max((n for n in range(1, h+1) if pow(c, f(n), q)), default=0)
    return (s, 1 if q == 2 else 2, 'nil', h)


def cases():
    for t in (1, 2, 3, 4, 10):
        for c in (-4, -1, 0, 1, 2, 3, 5, 8):
            for m in (1, 2, 4, 5, 8, 9, 12, 25):
                yield c, t, m
    for t in (1, 2, 3, 5, 10):
        for c, m in ((-6, 72), (6, 360), (-2, 144), (12, 1600), (8, 200),
                     (8, 2**15 * 25), (-5, 225), (3, 405), (10, 600),
                     (6, 2**9 * 3**7 * 5), (2, 2**14 * 9), (3, 3**11 * 16)):
            yield c, t, m
        for e in (2, 3, 5, 6, 7, 8, 12, 13, 18, 19):
            yield 2, t, 2**e
            yield -9, t, 3**(2*e-1)
    for c, m in ((8, 25), (3, 25), (18, 25), (58, 125), (8, 125), (58, 1000)):
        for t in (2, 10, 50):
            yield c, t, m


records, failures = [], []
for c, t, m in sorted(set(cases())):
    rows, i, length, s, d = witness(c, t, m)
    direct = [literal(n, c, t, m) for n in range(1, len(rows)+2)]
    parts = {q: local(c, t, p, q) for p, q in split(m)}
    actual = (s, d)
    expected = (max((z[0] for z in parts.values()), default=0),
                lcm(*(z[1] for z in parts.values())))
    if direct != rows + [rows[i]] or actual != expected:
        failures.append(dict(c=c, t=t, m=m, actual=actual, expected=expected,
                             state_rows=rows, direct=direct))
    records.append(dict(c=c, t=t, m=m, state=[i, length], output=actual,
                        factors=parts, literal=direct))

summary = dict(cases=len(records), literal_rows=sum(len(r['literal']) for r in records),
               mixed=sum(len({z[2] == 'nil' for z in r['factors'].values()}) == 2 for r in records),
               shortcut=sum(r['state'][0] > r['output'][0] for r in records),
               shorter_period=sum(r['state'][1] > r['output'][1] for r in records),
               discrepancies=len(failures), cpu_seconds=(process_time_ns() - start)/1e9)

if failures:
    raise ValueError(failures[:3])
assert (summary['cases'],summary['literal_rows'],summary['mixed'])==(486,3335,78)
assert (summary['shortcut'],summary['shorter_period'])==(6,7)
print('PASS',summary)
