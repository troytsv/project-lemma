"""Independent strip examples and a finite check of the repeating-row family."""
from itertools import combinations
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("assertions required")


def display(P):
    n = len(P[0])
    assert all(sorted(row) == list(range(n)) for row in P)
    return tuple(tuple(row.index(c) for c in range(n)) for row in P)


def moves(U, V, w, last):
    k, n = len(U), len(U[0])
    assert k == len(V) and last >= 3 and w > 0
    assert w <= n-last*w <= 2*w
    assert all(sorted(row) == list(range(n)) for row in (*U, *V))
    assert all(len(set(col)) == k for col in zip(*V, strict=True))
    # A single no-exchange coin means all source entries stay in their bins.
    for d in range(last+1):
        l, h = d*w, (d+1)*w if d < last else n
        for a, b in zip(U, V):
            assert set(a[l:h]) == set(b[l:h])
    step = max(abs(a.index(x)-b.index(x)) for a, b in zip(U, V) for x in a)
    assert step < 2*w
    totals = []
    for table in (U, V):
        row = {}
        for x, y in combinations(range(n), 2):
            row[x, y] = sum(abs(r.index(x)-r.index(y)) for r in table)
        totals.append(row)
    old, new = totals
    drift = 2*sum(abs(old[xy]-new[xy]) for xy in old)
    before, after = [sum(abs(d-Q(k*(n+1), 3)) for d in row.values()) for row in totals]
    assert 2*abs(after-before) <= drift
    return step, before, after, drift


def exchange(board, left, right):
    order = list(range(len(board[0])))
    order[left], order[right] = order[right], order[left]
    return tuple(tuple(row[c] for c in order) for row in board)


# The general Strip model permits a tail of size 2w. Strip.make would
# instead split this particular final bin. Neither test needs its global size hypotheses.
A = display(((6, 7, 3, 5, 4, 2, 1, 0),
             (0, 5, 6, 1, 7, 3, 4, 2),
             (1, 4, 7, 6, 0, 5, 2, 3),
             (2, 3, 1, 7, 6, 0, 5, 4)))
assert all(len(set(col)) == 4 for col in zip(*A))
B = exchange(A, 6, 7)
assert moves(A, B, 1, 6) == (1, 52, 64, 24)
assert moves(B, A, 1, 6) == (1, 64, 52, 24)
# The ordered drift has to pay exactly twice the absolute score change.
assert abs(64-52)*3 > 24

U = (tuple(range(10)),)*2
V = (U[0], tuple(i ^ 1 for i in U[0]))
W = exchange(V, 6, 9)
assert all(len(set(col)) == 1 for col in zip(*U))
assert moves(U, V, 2, 3)[1:3] == (Q(504, 3), Q(480, 3))
assert moves(U, W, 2, 3) == (3, Q(504, 3), Q(464, 3), 192)
assert moves(V, W, 2, 3) == (3, Q(480, 3), Q(464, 3), 160)
assert 3 > 2 and 3 < 2*2
print("PASS physical strips 4x8 drift 24 = 2*12 both signs, 2x10 movement 3, drift 192 with cancellation")

for z in (1, 2, 3):
    k, n = 24*z, 36*z
    # Written as displayed symbols at columns, not as the inverse maps in the theorem.
    board = tuple(tuple((c-4*(i//3)) % n for c in range(n)) for i in range(k))
    assert board[0] == board[1] == board[2] and board[3] != board[2]
    assert all(sorted(row) == list(range(n)) for row in board)
    worst = 0
    for x in range(n):
        counts = [0]*n
        for row in board:
            counts[row.index(x)] += 1
        pref = [0]
        for h in counts:
            pref.append(pref[-1]+h)
        if x == 0:
            assert pref[32*z] == k and 4*pref[1]-3 == 9
            # Old density on [0,32z) fails even after a 2z allowance.
            assert Q(k, n-1)*32*z + 2*z < k
        for b in range(n+1):
            worst = max(worst, max(4*(pref[b]-pref[a])-3*(b-a) for a in range(b+1)))
    assert worst == 9

for L in (111, 112, 113):
    n, k, q, s, t = 36*L**4, 24*L**4, 4, 3*L, 5*L**2
    w = 262144*q*q*s
    assert (4*w <= n) == (L >= 112)
    assert n <= s**4 and k <= t**2
    assert Q(160*k*n*w*w+6*n*n*t*w, n**3) == Q(80*2**44, 3*L**2)+Q(5*2**22, 2*L)
assert Q(7, 8)*7 > 7-1 and Q(7, 8)*8 == 8-1
print("PASS repeated-row allowance 9/4 attained, old full-interval bound fails, L=111/112 and q=7/8 distinguished")
