"""Literal checks for Question 3.1. All indices are positions, starting at 0."""
from collections import Counter
from itertools import product
import sys

if len(sys.argv) != 1:
    raise SystemExit("usage: examples.py")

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

# Second edition. Track actual chosen positions, with one mask for both tests.
def witnesses(rows, first, second):
    assert rows and len(first) == len(second) and all(len(x) == len(first) for x in rows)
    assert min(first + second) > 0
    assert all(any(a % m for a, m in zip(x, first, strict=True)) for x in rows)
    output = set()
    for mask in range(1, 1 << len(rows)):
        z = total(rows, mask)
        if (not any(a % m for a, m in zip(z, first, strict=True))
                and any(a % m for a, m in zip(z, second, strict=True))):
            output.add(mask)
    return output


def avoid_depths():
    """Exact finite check on (Z/4) x (Z/8), including repeated choices.

    Each mask contains all subset sums so far, including zero. Any representation
    of a nonzero target uses at least one position. Each new letter adds the
    translation of the old mask once. If S is contained in T, every continuation
    avoiding the target from T also avoids it from S. Each kept S comes from an
    actual prefix of this length, so inclusion pruning preserves existence.
    """
    group = list(product(range(4), range(8)))
    def code(i, j):
        return 1 << (8 * (i % 4) + j % 8)

    letters = [(i, j) for i, j in group if i % 2 or j % 4]
    forbidden = sum(code(i, j) for i, j in group if (i, j) != (0, 0) and not (i % 2 or j % 4))
    assert len(letters) == 28 and forbidden.bit_count() == 3
    shift = [[code(i + x, j + y) for i, j in group] for x, y in letters]
    frontier = [code(0, 0)]
    depths = [len(frontier)]
    for _ in range(9):
        nxt = set()
        for state in frontier:
            old = [i for i in range(32) if state >> i & 1]
            for image in shift:
                extended = state | sum(image[i] for i in old)
                if not extended & forbidden:
                    nxt.add(extended)
        frontier = []
        for state in sorted(nxt, key=lambda x: (x.bit_count(), x)):
            if not any(s & state == s for s in frontier):
                frontier.append(state)
        depths.append(len(frontier))
    assert all(depths[:-1]) and depths[-1] == 0
    return depths


def sign_choices(costs, capacity):
    return {s for s in range(1 << len(costs))
            if all(sum(c for i, c in enumerate(costs) if (s >> i & 1) == sign) <= capacity
                   for sign in (0, 1))}


# Four rows of the printed table, including the integer sums and the common
# canceller. Position numbers in the text begin at one.
for u, z, integer, w, lifted in ((0, 0, 0, 0, 0), (8, 2, -2, 4, 0),
                                 (16, 2, 2, 4, 4), (24, 0, 0, 0, 0)):
    assert not (u & t) and not (w & ~t)
    assert total(worked, u) == (integer,) and integer % 4 == z
    assert total(worked, u | w) == (lifted,) and lifted % 4 == 0
assert 0b10100 in witnesses(worked, (4,), (16,))
print("Modulo four. All four rows of the table and the witness at positions 3 and 5 passed.")

first, second = (2, 4), (4, 8)
eight = ((1, 0), (-1, 0)) + ((0, 1),) * 3 + ((0, -1),) * 3
assert not witnesses(eight, first, second)
nine = eight + ((0, 1),)
assert 0b100011100 in witnesses(nine, first, second)
print("Two coordinates, first (2,4), second (4,8). Minimal avoiding states at lengths 0-9:", avoid_depths())

# (0,6) has period 2 in *both* tests when the second moduli are (4,12).
# Repeating forever cannot help. Already the first two positions work for (4,8).
copies = ((0, 6),) * 9
assert tuple((2 * 6) % m for m in (4, 12, 8)) == (0, 0, 4)
assert not witnesses(copies, first, (4, 12)) and 3 in witnesses(copies, first, second)
assert 12 % 4 == 0 and 12 % 8 != 0
# An inactive coordinate may have arbitrary positive second modulus.
assert witnesses(((0, 1),) * 3, (1, 2), (3, 4)) == {3, 5, 6}
print("Changing 8 to 12 admits arbitrarily many (0,6). Inactive coordinate passed.")

# In a single coordinate both signs matter. Taking positions 1 and 2 works
# for 2,2, not for 2,-2. Both inputs have identical first residues.
assert sign_choices([2, 2], 3) == {1, 2}
assert sum([2, 2, 2]) == 2 * 3 and not sign_choices([2, 2, 2], 3)
assert sign_choices([2, 2, 2], 4) and not sign_choices([4], 3)
assert not witnesses(((2,), (-2,)), (4,), (8,))
assert witnesses(((2,), (2,)), (4,), (8,)) == {3}
assert all(witnesses(tuple((i,) for i in xs), (4,), (8,)) for xs in product((2, 6), repeat=3))
print("Modulo 4 then 8, three even terms always force. Two may avoid. Combined capacity fails.")

# Every identity maximum works, while insisting only on a nonzero product
# leaves zero on the complement for a particular avoiding list.
full, value, coeff = table(wrong, 4, 2)
choices = [s for s in subsets(full) if (0,) in coeff[s]]
maxima = [s for s in choices if s.bit_count() == max(x.bit_count() for x in choices)]
assert len(maxima) == 4 and coeff[3] and not coeff[full ^ 3]
assert all(coeff[s] and coeff[full ^ s] for s in maxima)
# Weakening "largest" by one already fails at T empty.
full, value, coeff = table(((2,), (-2,)), 4, 2)
assert (0,) in coeff[0] and (0,) in coeff[1] and not coeff[full]
assert value[1] == (2,) and coeff[0].get((2,), 0) == 0

# With no active coordinates there are no admissible positive lists. The
# empty sequence is admissible at length zero, and has no nonempty subset.
assert admissible((), 2) and not good((), 2)
assert not admissible(((),), 2) and not admissible(((9,),), 1)
assert not sign_choices([4], 3) and sign_choices([], 0) == {0}
# A non-surjective A into (Z/2)^2 can force at three instead of five.
# Take H=Z/4, B the identity, A(x)=(x mod 2, 0). Every admissible triple
# repeats an odd residue, and pB(z)=0 implies A(z)=0.
assert all(any(sum(xs[i] for i in range(3) if mask >> i & 1) % 4 == 2 for mask in range(1, 8))
           for xs in product((1, 3), repeat=3))
assert all(z % 2 == 0 for z in range(4) if 2 * z % 4 == 0)
# If an admissible term is replaced by a zero, one nonzero image still
# exists but the product on the side containing zero always vanishes.
full, _, coeff = table(((1,), (0,)), 2, 2)
assert not good(((1,), (0,)), 2)
assert all(not coeff[s] or not coeff[full ^ s] for s in subsets(full))
print("Four identity maxima passed. Weaker maxima, omitted surjectivity and a zero term failed.")


def reachable(rows):
    # Integer sums rather than residues. Updating from a snapshot uses each
    # position at most once. Zero never witnesses failure of square divisibility.
    answer = {(0,) * len(rows[0])}
    for x in rows:
        answer |= {tuple(a + b for a, b in zip(y, x, strict=True)) for y in answer}
    return answer


def square_hits(rows):
    return {x for x in reachable(rows) if not any(mod(x, 4)) and any(mod(x, 16))}


old = deck(3, 4)
assert len(old) == 18 and admissible(old, 4) and not square_hits(old)
assert square_hits(old + ((1, 0, 0),)) == {(4, 0, 0)}
assert reachable(eight) == {total(eight, mask) for mask in range(1 << 8)}
print("Three coordinates modulo 4 then 16. Signed length 18 avoids, length 19 after appending e_1 succeeds.")
