"""Recompute the published starter table and the ternary pair-sum certificate."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import re


def orbit(points):
    return {frozenset((x + shift) % 13 for x in points) for shift in range(13)}


def representatives(size):
    unseen = set(map(frozenset, combinations(range(13), size)))
    result = []
    while unseen:
        representative = min(unseen, key=lambda s: tuple(sorted(s)))
        translates = orbit(representative)
        assert len(translates) == 13 and translates <= unseen
        unseen -= translates
        result.append(representative)
    return result


def main():
    if not __debug__:
        raise SystemExit("This checker requires assertions enabled.")
    root = Path(__file__).resolve().parents[1]
    seed = json.loads((root / "checks/tabu-initial.json").read_text())["base_blocks"]
    manuscript = (root / "paper/paper.tex").read_text(encoding="utf-8")
    table = re.findall(r"\\mathtt\{([0-9A-C]{6})\}", manuscript)
    assert [[int(digit, 16) for digit in word] for word in table] == seed
    assert len(seed) == 22 and all(len(set(s)) == 6 for s in seed)
    blocks = set.union(*(orbit(s) for s in seed))
    assert len(blocks) == 286
    histograms = []
    for size in (3, 4):
        counts = Counter(q for b in blocks for q in combinations(sorted(b), size))
        histograms.append(Counter(counts.get(q, 0) for q in combinations(range(13), size)))
    assert histograms == [{20: 286}, {5: 39, 6: 637, 7: 39}]
    triples, fours = representatives(3), representatives(4)
    assert (len(triples), len(fours)) == (22, 55)
    error = sum((sum(q <= b for b in blocks) - 6) ** 2 for q in fours)
    assert error == 6
    vectors = []
    for q in fours:
        translates = orbit(q)
        vectors.append(tuple(sum(t <= s for s in translates) % 3 for t in triples))
    pair_sums = {tuple((x + y) % 3 for x, y in zip(a, b))
                 for a, b in combinations_with_replacement(vectors, 2)}
    assert len(pair_sums) == 1540
    print("22 printed starters, 286 blocks, all 286 triples, all 715 four-sets,"
          " squared orbit error 6, and 1540 distinct ternary pair sums verified.")


if __name__ == "__main__":
    main()
