"""Audit the word census independently and count orbits fixing the transverse word."""
from collections import Counter
from itertools import combinations, product
import json
from time import process_time

import pencil_eight_probe as probe


def independent_families():
    words = tuple(product(range(3), repeat=4))
    edges = [set() for _ in words]
    for u, v in combinations(range(len(words)), 2):
        if sum(a != b for a, b in zip(words[u], words[v])) in (2, 3):
            edges[u].add(v)
            edges[v].add(u)
    clean = {i for i in edges[0] if words[i].count(0) == 1}
    costly = edges[0] - clean
    result = set()

    def extend(prefix, candidates, need):
        if need == 0:
            result.add(tuple(sorted(prefix)))
            return
        while len(candidates) >= need:
            v = max(candidates)
            candidates.remove(v)
            extend((*prefix, v), candidates & edges[v], need - 1)

    for count in range(3):
        for pair in combinations(costly, count):
            if count == 2 and pair[1] not in edges[pair[0]]:
                continue
            live = clean.intersection(*(edges[i] for i in pair))
            for size in (7, 8):
                extend((0, *pair), live.copy(), size - 1 - count)
    return words, result


def generators(words, doubled):
    index = {w: i for i, w in enumerate(words)}
    for j in range(4):
        def flip(w):
            v = list(w)
            if v[j]:
                v[j] = 3 - v[j]
            return index[tuple(v)]
        yield tuple(map(flip, words))
    for j in range(3):
        if j + 1 == doubled:
            continue
        def swap(w):
            v = list(w)
            v[j], v[j + 1] = v[j + 1], v[j]
            return index[tuple(v)]
        yield tuple(map(swap, words))


def orbits(families, moves):
    remaining = set(families)
    while remaining:
        root = min(remaining)
        remaining.remove(root)
        pending = [root]
        count = 1
        while pending:
            state = pending.pop()
            for move in moves:
                nxt = tuple(sorted(move[i] for i in state))
                assert nxt in families
                if nxt in remaining:
                    remaining.remove(nxt)
                    pending.append(nxt)
                    count += 1
        yield root, count


def check_positive_center_control(doubled, full):
    anchors = (2,) * doubled + (1,) * (4 - doubled)
    seed = (0,)
    answer = probe.center_witness(seed, probe.residual_word_budgets(seed), anchors, full, lambda: None)
    assert isinstance(answer, tuple) and len(answer) == 12 - sum(anchors) - (not full)
    center = 1 << 14
    rows = [(center | (7 << (3 * j))) for j, m in enumerate(anchors) for _ in range(m)]
    rows.extend([probe.WORD_MASKS[0]] * 2)
    rows.extend(center | m for m in answer)
    for i, row in enumerate(rows):
        hits = [(row & other).bit_count() for j, other in enumerate(rows) if i != j]
        assert min(hits) >= 1 and sum(v - 1 for v in hits) <= 5
        if full and row & center:
            assert sum(v - 1 for v in hits) == 5


def main():
    start = process_time()
    words, families = independent_families()
    assert words == probe.WORDS
    observed = list(probe.word_families({7: Counter(), 8: Counter()}, lambda: None))
    assert len(observed) == len(families) and set(observed) == families
    report = {}
    for doubled in (1, 2, 3):
        moves = list(generators(words, doubled))
        anchors = (2,) * doubled + (1,) * (4 - doubled)
        for full in (False, True):
            check_positive_center_control(doubled, full)
        for size in (7, 8):
            batch = {f for f in families if len(f) == size}
            cases = list(orbits(batch, moves))
            assert sum(n for _, n in cases) == len(batch)
            for root, _ in cases:
                for full in ((True,) if size == 7 else (False, True)):
                    checked = probe.center_witness(root, probe.residual_word_budgets(root),
                                                   anchors, full, lambda: None)
                    assert checked in ("no_candidates", "no_multiset")
            report[f"{doubled}_doubled_rays_{size}_words"] = {
                "labelled": len(batch), "orbits": len(cases)}
    print(json.dumps({"counts": report, "positive_center_controls": 6,
                      "cpu_seconds": round(process_time() - start, 3)}, indent=2))


if __name__ == "__main__":
    main()
