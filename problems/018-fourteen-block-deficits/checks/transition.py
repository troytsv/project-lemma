"""Audit the numbers printed in paper.tex against the released designs and the 018 proof."""
from collections import Counter
from threshold import ARCHIVED
from itertools import combinations
import json
from math import comb
from pathlib import Path
import re
from time import process_time

if not __debug__:
    raise RuntimeError("Please enable assertions.")
start = process_time()
here = Path(__file__).resolve().parent
tex = (here.parent / "paper/paper.tex").read_text(encoding="utf-8")
formal = here.parent / "formal/Mills018/Completion"


def numbers(s):
    return [int(a) for a in re.findall(r"-?\d+", s)]


def table(source, label, width):
    text = source.split(r"\label{tab:" + label + "}", 1)[1].split(r"\end{tabular}", 1)[0]
    header = text.split("points&", 1)[1].split(r"\\", 1)[0]
    assert numbers(header) == list(range(1, width+1))
    return [numbers(s) for s in text.splitlines() if re.match(r"^\d+&", s)]


def loads(masks, row, size):
    assert len(row) == len(masks) and min(row) >= 0 and max(masks) < 2**size
    assert all(a & b for a in masks for b in masks)
    return [sum(n for p, n in zip(masks, row) if p & (1 << i)) for i in range(size)]


def physical(masks, row, size, k, v):
    assert max(loads(masks, row, size)) <= k
    pts = [p for p, n in zip(masks, row) for _ in range(n)][:v]
    assert len(pts) == v >= k
    blocks = [{x for x, p in enumerate(pts) if p & (1 << i)} for i in range(size)]
    pairs = set(combinations(range(v), 2))
    for pad in (False, True):
        for block in blocks:
            if pad:
                block.update(sorted(set(range(v)) - block)[:k-len(block)])
                assert len(block) == k
        assert {p for b in blocks for p in combinations(sorted(b), 2)} == pairs
    print(f"{size} blocks, capacity {k}, {v} points, {len(pairs)} pairs")


seed = json.loads((here / "seeds.json").read_bytes())
masks, band = [numbers(s) for s in re.findall(r"\\begin{gathered}(.*?)\\end{gathered}", tex, re.S)]
masks += numbers(tex.split("Append the masks ")[1].split(" to the fourteen")[0])
assert masks == seed["masks"]
price = numbers(tex.split("prices \\(y=(")[1].split(")")[0])
pos = numbers(tex.split("patterns in positions \\(")[1].split("\\)")[0])
fours = [masks[j-1] for j in pos]
assert len(fours) == 9 and fours == [p for p, n in zip(masks, seed["step"]) if n == 5]
assert sum(price) == 69 and len(price) == 14
assert all(sum((p >> i) & 1 for p in fours) <= y for i, y in enumerate(price))
kept = 0
for p in range(2**14):
    if all(p & q for q in masks[:14]):
        kept += 1
        cost = sum(y for i, y in enumerate(price) if p & (1 << i))
        hits = [(p & q).bit_count() for q in fours]
        assert sum((h-1) % 3 for h in hits) <= cost-21
        if p == 617:
            assert cost == 24 and [j for j, h in zip(pos, hits) if h == 2] == [3, 5, 7]
assert kept == 9002
print("Modular check passed on 9,002 masks, including the example 617.")

E = {1, 2, 6, 7, 11, 14, 15, 18, 19}
assert numbers(tex.split(r"\cE=\{")[1].split(r"\}")[0]) == sorted(E)


def target(k):
    return 23*k//7 - int(k % 21 in E)


arrays = re.findall(r"\\begin{array}{[^}]+}(.*?)\\end{array}", tex, re.S)
orders, _, modular, boundary = [
    [numbers(line.split("&", 1)[1]) for line in a.splitlines() if "&" in line] for a in arrays]
assert orders == [list(range(293, 301)), [14]*2 + [15]*6]
assert modular[0] == list(range(7))
for k in range(21, 42):
    v, j = 23*k//7, k % 7
    assert modular[1][j] == 69*k-21*v
    assert modular[2+(k-21)//7][j] == 9*((4*k-v) % 3)
    assert (9*((4*k-v) % 3) > 69*k-21*v) == (k % 21 in E)
assert boundary[0] == [k for k in range(6, 33) if k % 21 in E]
assert boundary[1] == [7*(27*(23*k//7)-88*k) for k in boundary[0]]
assert [k for k, d in zip(*boundary) if d < 0] == [6]
assert 5*33 > 27*6 and target(5) == 16 and target(6) == 18
margins = [(4*(target(k)+1)-13*k, 10*k-3*(target(k)+1)) for k in range(13, 34)]
assert tuple(map(min, zip(*margins))) == (1, 0) and 4*69-13*21 == 10*21-3*69 == 3
for k, v, lhs, rhs in [(27, 88, 1866, 1863), (90, 295, 6213, 6210)]:
    assert target(k) == v-1 and 27*v >= 88*k and 21*v+9*((4*k-v) % 3) == lhs > rhs == 69*k
print("The printed 21 classes, density endpoints, orders and first-order bounds agree.")


def read_seeds(source):
    rows = table(source, "seeds", 17)
    assert rows == [[r, target(21+r), *row] for r, row in enumerate(seed["rows"])]
    for r, v, *data in rows:
        assert max(loads(masks, data, 14)) <= 21+r and sum(data) == v
    return [row[2:] for row in rows]


rows = read_seeds(tex)
step = rows[0]
assert loads(masks, step, 14) == [21]*14
for r, nonzero in [(0, [3, 6, 6, 6]), (6, [3, 8, 8, 8])]:
    assert [n for n, p in zip(rows[r], masks) if p % 2 and n] == nonzero
for k in range(6, 21):
    row = [a-b for a, b in zip(rows[k], step)]
    assert (min(row) < 0) == (k in (10, 14))
    if k in ARCHIVED:
        ms, ns = ARCHIVED[k]
        assert sum(ns) == target(k)
        physical(ms, ns, 14, k, target(k))
    else:
        assert sum(row) == target(k) and max(loads(masks, row, 14)) <= k
physical(masks, rows[6], 14, 27, 87)
row90 = [a+3*b for a, b in zip(rows[6], step)]
assert sum(row90) == 294
physical(masks, row90, 14, 90, 294)

lean = (formal / "Band27.lean").read_text(encoding="utf-8")
vectors = [numbers(s) for s in re.findall(r"!\[([\d,]+)\]", lean)]
fifteen = table(tex, "band", 20)
assert [band] + [r[2:] for r in fifteen] == vectors
assert [r[0] for r in fifteen] == [*range(13, 22), 9, 34]
for k, v, *row in fifteen:
    assert v == sum(row) == 10*k//3 - int(k == 16)
    assert max(loads(band, row, 15)) <= k
assert fifteen[3][1]+30 == 82 and 10*25//3 == 83
for v in [88, 90, 295, 300]:
    n = 3 if v <= 90 else 10
    physical(band, [n*x for x in fifteen[-2][2:]], 15, 9*n, v)
archive = json.loads((here / "fifteen-blocks.json").read_bytes())["designs"]
text = (formal / "Transition.lean").read_text(encoding="utf-8")
expected = [numbers(s) for s in re.findall(r"!\[([\d,]+)\]", text)]
actual = []
for v, k in [(53, 16), (83, 25), (81, 24)]:
    blocks = archive[f"C({v},{k},2)"]
    assert len(blocks) == 15 and all(len(b) == len(set(b)) == k for b in blocks)
    assert {p for b in blocks for p in combinations(sorted(b), 2)} == set(combinations(range(1, v+1), 2))
    if k in (16, 25):
        counts = Counter(sum(1 << j for j,b in enumerate(blocks) if x in b) for x in range(1, v+1))
        actual.extend([sorted(counts), [counts[x] for x in sorted(counts)]])
    print(f"Separate archived cover at {k}, {v} points, {comb(v, 2)} pairs")
assert actual == expected
try:
    read_seeds(tex.replace("6&87&6&3&6&7", "6&87&7&3&6&6", 1))
except AssertionError:
    print("Rejected the altered row-six multiplicities with the same row sum.")
else:
    raise AssertionError("The altered row-six control passed.")
print(f"Manuscript arithmetic passed in {process_time()-start:.3f} Python process CPU seconds.")
