"""Check the physical cut certificate by direct enumeration, without Lean or an LP."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import ast
import re


def subsets(n, k):
    return [sum(1 << i for i in p) for p in combinations(range(n), k)]


WEIGHTS = {(0, 0): 176, (0, 1): 21, (0, 3): -8, (0, 7): -78,
           (1, 1): -12, (1, 6): 5}


def within(h):
    return sum(w * (comb(h[i], 2) if i == j else h[i] * h[j])
               for (i, j), w in WEIGHTS.items())


def price(h):
    return 16 + 300 * (h[0] + h[7]) - 8 * (h[1] + h[6]) + within(h) + within(h[::-1])


def polynomial(k):
    return 668 - 308 * k + 68 * comb(k, 2) - 12 * comb(k, 3)


def shifted(j, order):
    return prod(j - 2 - t for t in range(order)) // (1, 1, 2, 6)[order]


def profiles():
    # Summing (j-3)(j-4)/2 gives 32, whence 6(h0+h7)+3(h1+h6)+(h2+h5)=32.
    for a, b, c, d in product(range(6), range(11), range(11), range(6)):
        if 6 * (a+d) + 3 * (b+c) > 32:
            continue
        h = [a,b,0,0,0,0,c,d]
        # For cells 2..5 the shifted binomials form a triangular matrix.
        for t, target in reversed(list(enumerate((80, 120, 72, 16)))):
            h[t + 2] = target - sum(n * shifted(j, t) for j, n in enumerate(h))
        if min(h) >= 0:
            assert [sum(n * comb(j, t) for j, n in enumerate(h)) for t in range(4)] == [80,280,392,280]
            yield tuple(h)


def main():
    sides = subsets(16, 8)
    B = (1 << 7) - 1
    marginal = Counter((s & B).bit_count() for s in sides)
    assert [marginal[i] for i in (0,1,6,7)] == [9,252,252,9]
    kernels = []
    for k in range(7):
        C = (1 << k) - 1 + (((1 << (7 - k)) - 1) << 7)
        assert B.bit_count() == C.bit_count() == 7 and (B & C).bit_count() == k
        counts = Counter(tuple(sorted(((s & B).bit_count(), (s & C).bit_count()))) for s in sides)
        kernels.append(sum(w * counts[key] for key, w in WEIGHTS.items()))
    assert kernels == [polynomial(i) for i in range(7)] == [668,360,120,-64,-204,-312,-400]
    assert kernels[0] != 2 * polynomial(0)
    all_profiles = list(profiles())
    good = {min(h,h[::-1]): price(h) for h in all_profiles if h[0]+h[7]==0 and max(h[1],h[6])<=1}
    assert sorted(good.values()) == [8,10,16]
    for h in all_profiles:
        assert price(h) <= (16 if h[0]+h[7]==0 and max(h[1],h[6])<=1 else 0)
    row = [comb(7,t) * (m-1) for t, m in enumerate((80,35,14,5))]
    per_block = sum(a*b for a,b in zip(row, (668,-308,68,-12)))
    total = 16 * len(sides) // 2 + 300 * 80 * marginal[0] - 8 * 80 * marginal[1] + 40 * per_block
    assert per_block == -3648 and total == 11760 and total // 16 == 735
    assert (16 * 735 - (comb(16,7)-80)) // 2 == 200

    # Physical positive control with a different index. Compute the same total in two orders.
    source = Path(__file__).resolve().parents[1] / "formal/HalvingHostChee.lean"
    data = source.read_text(encoding="utf-8")
    host = [word for name in ("movesAChee", "movesBChee")
            for word in ast.literal_eval(re.search(name + r" : List Nat := (\[.*?\])", data)[1])]
    assert len(host) == len(set(host)) == 160 and all(b.bit_count()==7 for b in host)
    assert all(sum(b&t==t for b in host)==10 for t in subsets(16, 3))
    physical = 0
    for s in sides:
        if s & 1:
            h = Counter((s & block).bit_count() for block in host)
            physical += price([h[j] for j in range(8)])
    pairs = sum(polynomial((b & c).bit_count()) for b, c in combinations(host, 2))
    assert physical == 16*6435 + 300*len(host)*9 - 8*len(host)*252 + pairs
    print(f"{len(all_profiles)} oriented profiles; three useful profiles up to side reversal.")
    print(f"Seven pair kernels {kernels}; physical index-ten control {physical}.")
    print("Index five: total 11760, at least 735 useful cuts and at least 200 adjacent pairs.")


if __name__ == "__main__":
    main()
