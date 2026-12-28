"""Exact m=2, p=5 tie and shared-draw control. The two draws test sensitivity only."""

from fractions import Fraction as F
from itertools import permutations, product
import json


Z = ((0, 0), (1, 0), (0, 1), (1, 1), (0, 0))
T = (1, 2)
LABELS = tuple(product(range(len(Z)), T))
ROWS = tuple(product(Z[1:4], T))
LEFT, RIGHT, OTHER = (0, 1), (4, 1), (0, 2)
LAW = {"A": F(1, 3), "B": F(2, 3)}


def key(b, j, draw, label):
    a, x = label
    t = F(b[0] * Z[a][0] + b[1] * Z[a][1], 2) + F(j * x, 5)
    u = 2 * abs(t - round(t))
    if draw == "B" and Z[a] == (0, 0) and u == F(2, 5):
        return F(1, 5)
    return u


def orders(b, j, draw):
    scores = {v: key(b, j, draw, v) for v in LABELS}
    blocks = [[v for v in LABELS if scores[v] == s] for s in sorted(set(scores.values()))]
    assert list(map(len, blocks)) == ([2, 3, 2, 3] if draw == "A" else [4, 1, 2, 3])
    total = dict.fromkeys(LABELS, F(0))
    gap = F(0)
    for count, parts in enumerate(product(*map(permutations, blocks)), 1):
        order = sum(parts, ())
        assert len(order) == 10 and set(order) == set(LABELS)
        pos = {v: F(2 * i + 1, 20) for i, v in enumerate(order)}
        for v in LABELS:
            total[v] += pos[v]
        gap += abs(pos[LEFT] - pos[RIGHT])
    assert count == (144 if draw == "A" else 288)
    mid = {v: total[v] / count for v in LABELS}
    for v, s in scores.items():
        below = sum(t < s for t in scores.values())
        tied = sum(t == s for t in scores.values())
        assert mid[v] == F(2 * below + tied, 20)
    return mid, gap / count, count


def check():
    assert len(set(LABELS)) == 10 and len(set(ROWS)) == 6
    assert LEFT != RIGHT and Z[LEFT[0]] == Z[RIGHT[0]]
    shared = independent = ordered = order_a = F(0)
    count = 0
    for b, j in ROWS:
        mids = {}
        for draw, w in LAW.items():
            m, gap, n = orders(b, j, draw)
            mids[draw] = m
            count += n
            assert m[LEFT] == m[RIGHT] == (
                F(17, 20) if j == 2 else F(7, 20) if draw == "A" else F(1, 5))
            assert gap == (F(1, 6) if j == 1 and draw == "B" else F(2, 15))
            assert abs(m[LEFT] - m[OTHER]) == (F(1, 2) if draw == "A" else F(13, 20))
            if draw == "A":
                order_a += gap
            ordered += w * gap
            shared += w * abs(m[LEFT] - m[RIGHT])
        split = sum(w * v * abs(mids[d][LEFT] - mids[e][RIGHT])
                    for d, w in LAW.items() for e, v in LAW.items())
        assert split == (F(1, 15) if j == 1 else 0)
        independent += split
    shared, independent, ordered = (v / len(ROWS) for v in (shared, independent, ordered))
    assert shared == 0 and independent - shared == F(1, 30)
    assert ordered == F(13, 90) and ordered != shared
    return dict(rows=len(ROWS), labels=len(LABELS), orders=count, order_A=str(order_a / len(ROWS)),
                mean_order=str(ordered), shared=str(shared), independent=str(independent))


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
