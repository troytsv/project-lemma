"""Literal checks for Question 3.1. All indices are positions, starting at 0."""
from collections import Counter
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so that all checks are active.")


def subsets(mask):
    u = mask
    while True:
        yield u
        if not u:
            return
        u = (u - 1) & mask


def total(rows, mask):
    return tuple(sum(row[j] for i, row in enumerate(rows) if mask >> i & 1)
                 for j in range(len(rows[0])))


def mod(x, n):
    return tuple(a % n for a in x)


def admissible(rows, n):
    return all(any(mod(x, n)) for x in rows)


def good(rows, n):
    answer = Counter()
    for s in subsets((1 << len(rows)) - 1):
        if s:
            z = total(rows, s)
            if not any(mod(z, n)) and any(mod(z, n * n)):
                answer[s.bit_count()] += 1
    return answer


def deck(r, n):
    return tuple(tuple(sign * int(i == j) for j in range(r))
                 for i, sign, _ in product(range(r), (1, -1), range(n - 1)))


def table(rows, n, p):
    """Signed expansion by subsets, independent of the Lean recurrence."""
    full = (1 << len(rows)) - 1
    values = {u: mod(total(rows, u), n) for u in subsets(full)}
    coeff = {}
    for s in subsets(full):
        row = Counter()
        for u in subsets(s):
            row[values[u]] += (-1) ** (s.bit_count() - u.bit_count())
        coeff[s] = {x: v % p for x, v in row.items() if v % p}
    return full, values, coeff


def check_choices(rows, n, p):
    full, v, c = table(rows, n, p)
    zero = v[0]
    d = len(zero) * (n - 1)
    assert c[0] == {zero: 1} and all(s.bit_count() <= d for s in c if c[s])
    opts = [s for s in c if zero in c[s]]
    assert opts
    selected = [s for s in opts if s.bit_count() == max(x.bit_count() for x in opts)]
    hits = 0
    for t in selected:
        rem = full ^ t
        for u in subsets(rem):
            opposite = tuple(-a % n for a in v[u])
            assert c[t][opposite] == c[t][zero]
            assert any(v[w] == opposite for w in subsets(t))
        if rem.bit_count() <= d:
            continue
        possible = [s for s in subsets(rem) if c[s]]
        mx = max(a.bit_count() for a in possible)
        assert mx <= d
        for a in possible:
            if a.bit_count() != mx:
                continue
            for i, row in enumerate(rows):
                if not ((rem ^ a) >> i & 1):
                    continue
                assert not c[a | (1 << i)]
                for x in c[a]:
                    for k in range(n + 1):
                        y = tuple((val + k * step) % n for val, step in zip(x, row))
                        assert c[a][y] == c[a][x]
                        assert any(v[u] == y for u in subsets(rem ^ (1 << i)))
                        assert any(all((b + z) % n == 0 for b, z in zip(v[w], y))
                                   for w in subsets(t))
                    hits += 1
    if full.bit_count() > 2 * d:
        assert hits and good(rows, n)
    print("choice test", rows, "mod", n, "identity maxima", len(selected),
          "orbit checks", hits)


for r, n in [(1, 2), (2, 2), (1, 3), (3, 3), (1, 4), (2, 4), (1, 5)]:
    lower = deck(r, n)
    assert len(lower) == 2 * r * (n - 1) and admissible(lower, n)
    assert not good(lower, n)
    upper = lower + (lower[0],)
    assert admissible(upper, n)
    lengths = good(upper, n)
    assert lengths[n] > 0
    print("deck", r, n, "no witness at", len(lower), "append e_1", sorted(lengths.items()))

zeros = ((0, 0),) * 5
assert not admissible(zeros, 2) and not good(zeros, 2)
short = ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1))
assert admissible(short, 2) and good(short, 2) == Counter({3: 3})
check_choices(short, 2, 2)

twos = ((2,),) * 7
assert admissible(twos, 4) and good(twos, 4) == Counter({2: 21, 4: 35, 6: 7})
assert (4 * 2) % 4 == 0 and (4 * 2) % 16 == 8
check_choices(twos, 4, 2)
check_choices(deck(1, 4) + ((1,),), 4, 2)
check_choices(((1,), (-1,), (2,), (-2,), (1,)), 3, 3)

# Wrong first maximum. T uses positions 0,1. Its identity coefficient
# vanishes despite two zero-projection subsets. The value 2 has no canceller.
wrong = ((1,), (-1,), (2,), (-2,))
assert admissible(wrong, 4) and not good(wrong, 4)
full, v, c = table(wrong, 4, 2)
assert c[3] == {(1,): 1, (3,): 1}
assert [u for u in subsets(3) if v[u] == (0,)] == [3, 0]
assert all(not c[a] for a in subsets(full) if a.bit_count() > 2)
assert v[4] == v[8] == (2,) and (2,) not in {v[w] for w in subsets(3)}
assert mod(total(wrong, 4), 16) != mod(total(wrong, 8), 16)
check_choices(wrong, 4, 2)

# A one-position local maximum at T={0} does not suffice either.
local = ((1,), (-1,), (-1,))
full, v, c = table(local, 4, 2)
assert admissible(local, 4) and not good(local, 4)
assert (0,) in c[1] and (0,) not in c[3] and (0,) not in c[5] and (0,) in c[7]
assert v[6] == (2,) and (2,) not in {v[w] for w in subsets(1)}
check_choices(local, 4, 2)
print("Adversaries passed: zeros, exact size, nonunit, product maximum, local maximum.")

# Paper, example modulo four. Its displayed positions start at 1.
worked = wrong + ((2,),) * 3
assert admissible(worked, 4) and len(worked) == 7
full, v, c = table(worked, 4, 2)
assert all(not c[s] for s in subsets(full) if s.bit_count() > 2)
assert c[3] == {(1,): 1, (3,): 1} and (2,) not in {v[w] for w in subsets(3)}
t, a, spare = 0b101, 0b1010, 0b10000
assert t & a == 0 and (t | a) & spare == 0
assert c[t] == c[a] == {(i,): 1 for i in range(4)} and not c[a | spare]
assert {v[0], v[8]} == {v[0], v[4]} == {(0,), (2,)}
assert v[8] == v[spare] and total(worked, 8 | 4) == (0,)
assert total(worked, spare | 4) == (4,)
check_choices(worked, 4, 2)
print("Worked example: equal residues, same canceller, integer sums 0 and 4.")
