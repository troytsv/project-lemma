"""Independently verify the fractional 3-design on the sixteen labelled points."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def mask(labels):
    return sum(1 << i for i in labels)


def switched_root():
    """Reconstruct the Lee model from the quadratic residues modulo seven."""
    words = [tuple(0 if (i+j)%7 == 0 else 1 if (i+j)%7 in (1,2,4) else 3
                   for j in range(7)) for i in range(7)]
    words += [tuple(-x % 5 for x in row) for row in words] + [(0,)*7]
    original = {mask(i for i, row in enumerate(words) if row[j] in {a,(a+1)%5})
                for j in range(7) for a in range(5)}
    mark = 14
    permutation = [0,3,5,1,4,2,6,7,10,12,8,11,9,13,14]
    assert sorted(permutation) == list(range(15))
    changed = {mask(permutation[i] for i in range(15) if b >> i & 1)
               if b >> mark & 1 else b for b in original}
    assert len(changed-original) == len(original-changed) == 12
    return changed


def inspect(record):
    den = record["denominator"]
    assert type(den) is int and den > 0
    root = record["root"]
    assert len(root) == len(set(root)) == 35 and set(root) == switched_root()
    weights = {b | (1 << 15): den for b in root}
    for b, num in record["exterior"]:
        assert type(b) is int and 0 < b < 1 << 15 and b.bit_count() == 7
        assert type(num) is int and 0 < num < den and b not in weights
        weights[b] = num
    hits, pairs, root_triples = Counter(), Counter(), Counter()
    for b, w in weights.items():
        pts = [i for i in range(16) if b >> i & 1]
        assert len(pts) == 7
        for triple in combinations(pts, 3):
            hits[triple] += w
        if 15 in pts:
            ordinary = [i for i in pts if i != 15]
            pairs.update(combinations(ordinary, 2))
            root_triples.update(combinations(ordinary, 3))
    assert len(hits) == 560 and set(hits.values()) == {5*den}
    assert len(pairs) == 105 and set(pairs.values()) == {5}
    histogram = Counter(root_triples[t] for t in combinations(range(15),3))
    assert histogram == {1:222, 2:221, 3:12}
    assert root_triples[(0,2,8)] == 3
    assert len(weights) == 478 and sum(weights.values()) == 80*den
    return histogram


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization to check assertions.")
    record = json.loads((HERE/"positive-13.json").read_bytes())
    histogram = inspect(record)
    altered = json.loads(json.dumps(record))
    altered["exterior"][0][1] -= 1
    try:
        inspect(altered)
    except AssertionError:
        pass
    else:
        raise AssertionError("An altered exterior numerator passed the physical test")
    print("All 560 physical triple sums are five; all 35 root weights are one.")
    print("Ordinary root-triple multiplicities:", dict(sorted(histogram.items())))
    print("Recovered the switched root, verified 443 rational exterior weights, rejected an altered numerator.")


if __name__ == "__main__":
    main()
