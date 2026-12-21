"""Check the constructions as sets of points, independently of the Lean proofs.

Run with Python >= 3.10 and assertions enabled. See README.md for data credits.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("run without -O")

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "formal"
ARCHIVE = json.loads((HERE / "originals.json").read_bytes())
A, B, C, D = [list(range(a, a+3)) for a in range(0, 12, 3)]
X, Y, Z = 12, 13, 14
GRID = [[a, 3+b, 6+(a+b) % 3, 9+(a-b) % 3] for a, b in product(range(3), repeat=2)]
STANDARD = (GRID + [A+[Y,Z], B+[Y,Z], B+[X,Z], B+[X,Y], C+[X,Z], D+[X,Y]]
            + [A+[i,X] for i in B])
ALT = (GRID + [A+[Y,Z], B+[X,Y], C+[X,Z], D+[X,Z], D+[Y,Z]]
       + [[i]+D+[X] for i in A] + [C+[9,Y], C+[10,Y], B+[11,Y,Z]])


def model(rows, weights):
    assert len(weights) == len(rows)
    assert all(isinstance(w, int) and w >= 0 for w in weights)
    assert all(len(r) == len(set(r)) for r in rows)
    assert len({frozenset(r) for r in rows}) == len(rows)
    return Counter({frozenset(r): w for r, w in zip(rows, weights, strict=True) if w})


def types(blocks, v, permutation=None):
    if permutation is None:
        permutation = range(len(blocks))
    assert sorted(permutation) == list(range(len(blocks)))
    return Counter(frozenset(permutation[j] for j, S in enumerate(blocks) if x in S)
                   for x in range(1, v+1))


def pairs(blocks):
    return {p for s in blocks for p in combinations(sorted(s), 2)}


def covers(blocks, v, k):
    pts = set(range(1, v+1))
    assert all(len(set(s)) == len(s) for s in blocks)
    return (all(set(s) <= pts and len(s) <= k for s in blocks)
            and pairs(blocks) == set(combinations(sorted(pts), 2)))


def expand(counter, v, k, b=15):
    blocks = [set() for _ in range(b)]
    for x, pattern in enumerate(counter.elements(), 1):
        assert set(pattern) <= set(range(b))
        for j in pattern:
            blocks[j].add(x)
    assert sum(counter.values()) == v
    assert covers(blocks, v, k)
    assert types(blocks, v) == counter
    return blocks


def restriction(blocks, v, k):
    result = []
    for block in blocks:
        kept = set(block) & set(range(1, v+1))
        kept.update(sorted(set(range(1, v+1))-kept)[:k-len(kept)])
        result.append(kept)
    assert len(set(map(frozenset, result))) == len(blocks) == 16
    assert all(len(s) == k for s in result) and covers(result, v, k)
    # Each is necessary in this example. Optimality requires the separate proof.
    miss = [v*(v-1)//2-len(pairs(result[:i]+result[i+1:])) for i in range(16)]
    assert min(miss) > 0
    print(v, "points, 16 exact blocks of", k, "minimum missing pairs on deletion", min(miss))


def read(name):
    return (FORMAL / f"{name}.lean").read_text(encoding="utf-8")


def array(text, name):
    # These are data entries, never arbitrary Lean expressions.
    raw, = re.findall(r"^private def "+name+r" : .*? := !(\[[0-9,{}\[\]\s]+\])\s*$", text, re.M)
    return literal_eval(raw)


def transcription():
    result = {}
    for module in ("Grid78", "Other78", "Larger78"):
        text = read(module)
        rows = re.findall(r"theorem fit(\d+) : Fits (\d+) (\d+) (\d+) :=\s+"
                          r"assemble (\w+) !(\[[\d,]+\])", text)
        for title, b, v, k, name, mult in rows:
            key = tuple(map(int, (b, v, k)))
            assert title == v and key not in result
            result[key] = model(array(text, name), literal_eval(mult))
    assert len(result) == 27 and array(read("Build15"), "seed") == STANDARD
    return result


def target(k):
    q = 5*k//24
    return max(3*k+9*q//5, 4*k-3*(q+1))


def answer(k):
    return 1 if k < 2 else 86 if k == 26 else target(k)


def grid(k):
    x, r = divmod(4*k-answer(k), 3)
    d = k-3*x
    m = max(0, 3*d+2*r-k)
    u, odd = divmod(d-r-m, 2)
    return [x]*9+[d-3*r, m, u, u+odd, d, d]+[r]*3


def alternate(a):
    return model(ALT, [a]*9+[2*a, 2*a, 2*a-1, a-1, a-2]+[1]*6)


def obtain(k):
    if k == 2:
        return types(list(combinations(range(1, 7), 2)), 6)
    if k == 6:
        return types(ARCHIVE["C(19,6,2)"], 19)
    if k in (5, 10):
        a = k//5
        return model(STANDARD, [a]*9+[2*a-1, 2, a-1, a-1, 2*a, 2*a, 0, 0, 0])
    if k in (11, 16, 21):
        return alternate(k//5)
    return model(STANDARD, grid(k))


def history(stated):
    for v, k, b in [(19,6,15), (55,16,16), (58,17,16), (70,21,15)]:
        blocks = ARCHIVE[f"C({v},{k},2)"]
        assert len(blocks) == len(set(map(frozenset, blocks))) == b
        assert covers(blocks, v, k) and all(len(s) == k for s in blocks)
    # The list maps Canli's block order to our zero-based block labels.
    perm = [0,13,5,2,4,14,12,7,11,6,3,9,10,1,8]
    assert types(ARCHIVE["C(70,21,2)"], 70, perm) == alternate(4)
    perona = ARCHIVE["C(58,17,2)"]
    assert types(perona, 58) == stated.pop((16,58,17))
    restriction(perona, 57, 17)
    # Keep fourteen of the twenty-three types in de Heer and Muir.
    full = types(ARCHIVE["C(55,16,2)"], 55)
    base = stated.pop((16,89,26))
    assert len(full) == 23 and len(base) == 14 and base.keys() < full.keys()
    weights = [5,5,5,5,2,8,8,8,9,8,8,5,5,8]
    assert list(base.values()) == weights
    restriction(expand(base, 89, 26, 16), 87, 26)


def capacities():
    stated = transcription()
    history(stated)
    for k in (0, 1):
        assert covers([set()]*15, 1, k) and not covers([{1}]*15, 2, k)
    checked = 0
    for k in range(2, 51):
        v = answer(k)
        original = obtain(k)
        blocks = expand(original, v, k)
        checked += len(pairs(blocks))
        if k <= 26:
            assert original == stated.pop((15, v, k))
        else:
            assert target(k+24) == target(k)+81
            vector = [5]*9+[9,3,3,3,9,9]+[0]*3
            bumped = [u+t for u,t in zip(grid(k), vector, strict=True)]
            expand(model(STANDARD, bumped), v+81, k+24)
            assert all(len(s) == 24 for s in expand(model(STANDARD, vector), 81, 24))
    assert not stated
    print("N(0) through N(26)", [answer(k) for k in range(27)])
    print("checked", checked, "point pairs on capacities 2 through 50")
    assert [k for k in range(2, 51) if 26*(target(k)+1) < 87*k] == [3,6,7,12]
    assert min(8*target(k)-27*k for k in range(22, 46)) >= -13
    for k in range(2, 51):
        v = target(k)+1
        assert 5*v > 15*k+9*((4*k-v)//3)
    assert 5*57-15*17 == 30 > 9*((4*17-57)//3) == 27
    assert 5*87-15*26 == 45 == 9*((4*26-87)//3)
    assert 26*57-87*17 == 3 and 26*87 == 87*26
    assert target(26) == 87 and answer(26) == 86
    assert [(m, 3*(10*m+6)+24, 33*min(m+1, 3)) for m in (1,2,3)] == [
        (1,72,66), (2,102,99), (3,132,99)]


def transfers():
    src = read("TransferOne78")
    for v, k, hot, cold in [(57,17,0,2), (87,26,X,Z)]:
        if v == 57:
            extra = [A+[Y,Z], B+[Y,Z], C+[X,Z], D+[X,Y], [1]+B+[X], [2]+B+[X]]
            weights = [4]*3+[3]*6+[6,4,7,7,2,1]
        else:
            extra = [A+[Y,Z], A+[X,Z], B+[Y,Z], C+[X,Z], D+[X,Y]]
            extra += [A+[j,X] for j in B]+[A+[j,Y] for j in C]
            weights = [5]*9+[2,3,10,10,11]+[1]*6
        rows = model(GRID+extra, weights)
        mult, = re.findall(r"prescribe move"+str(v)+r" !(\[[\d,]+\])", src)
        assert rows == model(array(src, f"move{v}"), literal_eval(mult))
        blocks = expand(rows, v, k+1)
        assert [len(s) for s in blocks] == [k+(j == hot)-(j == cold) for j in range(15)]
        assert sum(map(len, blocks)) == 15*k and not covers(blocks, v, k)
        # Try to restore equal loads by changing just one incidence at either end.
        all_pairs = pairs(blocks)
        missed = []
        for x, y in product(blocks[hot], set(range(1, v+1))-blocks[cold]):
            trial = blocks.copy()
            trial[hot] = trial[hot]-{x}
            trial[cold] = trial[cold] | {y}
            assert all(len(q) == k for q in trial)
            missed.append(len(all_pairs-pairs(trial)))
        assert min(missed) > 0
        print(v, "one-place shift,", len(missed), "attempted repairs, minimum gap", min(missed))


def compatible(counter):
    return {frozenset(r) for r in combinations(range(15), 4)
            if all(s.intersection(r) for s in counter)}


def thresholds():
    text = read("Sharp78")
    rows = array(text, "border")
    assert len(rows) == 14 and list(map(len, rows)) == [4]*9+[5]*5
    assert all(len(x & y) == 1 for x, y in combinations(rows[:9], 2))
    assert sum(0 in row for row in rows[:9]) == 4
    heavy = model(rows, array(text, "amount"))
    assert all(len(s) == 9 for s in expand(heavy, 30, 9))
    assert 3*sum(heavy.values()) == 10*9
    text = read("Endpoint78")
    other = [A+[Y,Z], B+[Y,Z], B+[X,Z], C+[X,Z], C+[X,Y], D+[X,Y], GRID[0]+[X]]
    boundary = model(GRID[1:]+other, [5]*8+[8,6,2,7,1,8,5])
    assert boundary == model(array(text, "cardTypes"), array(text, "copies"))
    assert all(len(s) == 23 for s in expand(boundary, 77, 23))
    assert compatible(boundary) == set(map(frozenset, GRID))
    added = frozenset((1,2,4,5,X,Y))
    assert all(added & p for p in boundary) and not added.intersection(GRID[0])
    raw, = re.findall(r"private def extraType : Edge := (\{[\d,]+\})", text)
    assert added == literal_eval(raw)
    for t in (60,61,62,1000):
        example = Counter({p: t*n for p,n in boundary.items()})
        example[added] = 1
        w = sum(example.values())
        k = max(sum(n for p,n in example.items() if i in p) for i in range(15))
        assert w == 77*t+1 and k == 23*t+1 and 26*w-87*k == t-61 and 77*k-23*w == 54
        assert compatible(example) == set(map(frozenset, GRID[1:]))
    print("All 1365 candidate four-sets tested at the boundary and after perturbation.")


if __name__ == "__main__":
    capacities()
    transfers()
    thresholds()
    print("Construction and boundary controls passed.")
