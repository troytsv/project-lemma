"""Literal (3,4) board regressions for a folded seam and a boundary endpoint."""
from itertools import pairwise, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")


def leap(p, q):
    return sorted((abs(p[0] - q[0]), abs(p[1] - q[1]))) == [3, 4]


def check(walk, width, size, closed=False):
    assert len(walk) == len(set(walk)) == size
    assert all(0 <= y < 10 and 0 <= x < width for y, x in walk)
    edges = list(pairwise(walk + (walk[:1] if closed else [])))
    assert all(leap(p, q) for p, q in edges)
    middle = set(product(range(3, 7), range(width)))
    assert middle <= set(walk)
    jumps = [(p, q) for p, q in edges if p in middle and q in middle]
    assert len(jumps) == 1 + int(closed)
    return jumps


def folded_ring(a, outer=True):
    board = set(product(range(10), range(13)))
    # Name each middle mark by its row and column modulo seven.
    marks = {10*y + x % 7: (y, x) for y, x in board
             if 3 <= y <= 6 and (y+x-3) % 2 == a}

    def via(i, j):
        return sorted(p for p in board if leap(marks[i], p) and leap(marks[j], p))

    # The two crossed links at interface 3 would use the same square.
    assert via(42, 53) == via(43, 52) == [(8 if a == 0 else 1, 6)]
    for i in (0, 4):
        assert any(p != q for p in via(40+i, 51+i) for q in via(41+i, 50+i))

    # One lap using just the 01 and 45 crossings. At each end the
    # successive turns pair 02, 14 and 35. The two extras have column 6.
    order = [40, 36+10*a, 30, 31, 42, 52, 61, 60, 56+10*a, 50,
             41, 32, 33, 44, 55, 65, 64, 53, 43, 34, 35, 45, 54, 63, 62, 51]
    assert len(order) == len(marks) == 26 and set(order) == marks.keys()
    choices = [[pt for pt in via(i, j) if not outer or not 3 <= pt[0] <= 6]
               for i, j in pairwise(order + order[:1])]
    bridges = next(t for t in product(*choices) if len(set(t)) == len(t))
    ring = [p for i, q in zip(order, bridges) for p in (marks[i], q)]
    assert len(set(ring)) == 52 and all(leap(p, q) for p, q in pairwise(ring + ring[:1]))
    return ring


def start(ring, p):
    i = ring.index(p)
    return ring[i:] + ring[:i]


def cut(ring, p, q):
    arc = start(ring, p)
    if arc[2] != q:
        arc = [p] + arc[:0:-1]
    assert arc[2] == q
    return arc[2:] + [p]     # remove the intervening square


def seam():
    # Allowing a middle square as bridge can make two valid rings overlap.
    # Each of the following two lists passes its own ring test.
    bad0, bad1 = [folded_ring(a, False) for a in (0, 1)]
    assert set(bad0) & set(bad1)
    rings = [folded_ring(a) for a in (0, 1)]
    assert set(rings[0]).isdisjoint(rings[1])
    steps = [(p, q) for p in product([3], range(13))
             for q in product([6], range(13)) if leap(p, q)]
    assert len(steps) == 18
    for p, q in steps:
        a = p[1] % 2
        left = start(rings[a], p)
        walk = left[1:] + [p] + start(rings[1-a], q)
        assert check(walk, 13, 104) == [(p, q)]
    cycle = cut(rings[0], (3, 0), (3, 8)) + cut(rings[1], (6, 12), (6, 4))
    check(cycle, 13, 102, closed=True)


def boundary():
    raw = (Path(__file__).parent / "original" / "exhibits.txt").read_text(encoding="utf-8")
    header, *rows = raw.splitlines()[:11]
    assert header.split() == ["3", "12", "0", "96"]
    assert len(rows) == 10 and all(len(row.split()) == 12 for row in rows)
    visits = sorted((int(label), (y, x)) for y, row in enumerate(rows)
                    for x, label in enumerate(row.split()) if label != ".")
    assert [i for i, _ in visits] == list(range(1, 97))
    v = dict(visits)
    base = list(v.values())
    changed = base[30:6:-1] + [(1, 1), v[2], v[7], v[6], v[5], v[4], (0, 0)] + base[31:]

    marks = {(y, x) for y, x in product(range(3, 7), range(12))
             if x % 7 in (1, 2, 3) and (y+x) % 2 == 1}
    sites = {(y, x) for y, x in product(range(10), range(4, 8))
             if not 3 <= y <= 6 and (y+x) % 2 == 0}
    assert len(marks) == len(sites) == 12
    side = {p for p in sites if p[1] in (4, 7)}
    possible = {(p, q) for p, q in product(marks, side) if leap(p, q)}
    assert all(sum(q == s for _, q in possible) == 2 for s in side)
    inner = {p for p in marks if p[0] in (4, 5) and p[1] % 7 == 2}
    inner |= {p for p in sites - side if p[0] % 7 == 1}
    assert inner == set(base[22:26])
    for path, deficit, ends in [(base, 3, set()), (changed, 4, {(7, 7)})]:
        jump, = check(path, 12, 96)
        assert set(jump) == {(3, 6), (6, 10)} and marks.isdisjoint(jump)
        assert {path[0], path[-1]} & sites == ends
        used = set(pairwise(path)) | set(pairwise(reversed(path)))
        assert all(sum(p == m for p, _ in used) == 2 for m in marks)
        loss = {s: 2 - sum((m, s) in used for m in marks) for s in sites}
        assert all(loss[s] == 0 for s in sites - side)
        extras = {(p, q) for p, q in used if p in marks and q not in sites}
        assert sum(loss.values()) == len(possible - used) == len(extras) == deficit
        assert {(p, q) for p, q in used if p in inner and q not in inner} == {
            ((1, 5), (4, 1)), ((4, 9), (7, 5))}
        assert (v[32], v[31]) in possible
        assert ((v[32], v[31]) in used) == (path == base)
        assert ((v[32], (0, 0)) in extras) == (path == changed)
    assert v[31] == (7, 7) and v[32] == (4, 3)
    assert {q for p, q in used if p == v[31]} == {v[30]}


if __name__ == "__main__":
    seam()
    boundary()
    print("PASS 10x13 seam, 18 prescribed jumps and cycle, 10x12 boundary deficits 3 and 4")
