"""Reconstruct the physical permutation orbits without the certificate generator."""
from collections import Counter, deque
from itertools import combinations, permutations
import json
from pathlib import Path
from time import process_time


ROOT = Path(__file__).resolve().parent
POINTS = range(16)
TRIPLES = tuple(combinations(POINTS, 3))
TURN = (0, 8, 9, 1, 11, 3, 2, 10, 15, 7, 6, 14, 4, 12, 13, 5)
GENERATORS = [tuple(p ^ d for p in POINTS) for d in (1, 2, 4, 8)] + [TURN]


def closure(seed, maps):
    seen, work = {seed}, deque([seed])
    while work:
        for follower in maps(work.popleft()):
            if follower not in seen:
                seen.add(follower)
                work.append(follower)
    return seen


def group_size():
    found = closure(tuple(POINTS), lambda perm: (tuple(g[p] for p in perm) for g in GENERATORS))
    assert len(found) == 80
    assert all(len(set(p)) == 16 for p in found)
    return len(found)


def all_orbits(block_size):
    unseen = set(map(frozenset, combinations(POINTS, block_size)))
    orbits = []
    while unseen:
        orbit = closure(unseen.pop(), lambda block: (frozenset(g[p] for p in block) for g in GENERATORS))
        assert len(orbit) == 80
        orbits.append(orbit)
        unseen.difference_update(orbit)
    return orbits


def as_block(mask):
    return frozenset(p for p in POINTS if mask >> p & 1)


def signature(orbit):
    counts = Counter(t for b in orbit for t in combinations(sorted(b), 3))
    return tuple(counts[t] for t in TRIPLES)


def gf2_rank(blocks):
    ordinals = {t: i for i, t in enumerate(TRIPLES)}
    basis = {}
    for block in blocks:
        word = sum(1 << ordinals[t] for t in combinations(sorted(block), 3))
        while word:
            pivot = word & -word
            if pivot not in basis:
                basis[pivot] = word
                break
            word ^= basis[pivot]
    return len(basis)


def witness_passes(blocks, witness):
    return (len(witness) % 2 == 1 and len(set(witness)) == len(witness)
            and all(len(t) == 3 for t in witness)
            and all(sum(t <= b for t in witness) % 2 == 0 for b in blocks))


def linear_normalizer():
    powers = [TURN]
    for _ in range(3):
        powers.append(tuple(TURN[p] for p in powers[-1]))
    result = set()
    invertible = 0
    for basis in permutations(range(1, 16), 4):
        forward = [0]
        for v in basis:
            forward += [p ^ v for p in forward]
        if len(set(forward)) != 16:
            continue
        invertible += 1
        if any(all(forward[TURN[p]] == power[forward[p]] for p in POINTS) for power in powers):
            result.add(tuple(forward))
    assert invertible == 20160 and len(result) == 60
    return result


def main():
    start = process_time()
    data = json.loads((ROOT / "duals.json").read_text(encoding="utf-8"))
    assert group_size() == 80
    orbits = all_orbits(7)
    assert len(orbits) == 143
    assert len(all_orbits(3)) == 7
    signatures = [signature(orb) for orb in orbits]
    carrier_sets = set()
    for i, j in combinations(range(len(orbits)), 2):
        if all(x+y == 10 for x, y in zip(signatures[i], signatures[j])):
            carrier_sets.add(frozenset(orbits[i] | orbits[j]))
    assert len(carrier_sets) == len(data) == 12
    chee = frozenset(closure(as_block(33341), lambda b: (frozenset(g[p] for p in b) for g in GENERATORS)) |
                     closure(as_block(33847), lambda b: (frozenset(g[p] for p in b) for g in GENERATORS)))
    for entry in data:
        carrier = frozenset(map(as_block, entry["blocks"]))
        dual = [frozenset(t) for t in entry["witness"]]
        assert carrier in carrier_sets
        carrier_sets.remove(carrier)
        assert gf2_rank(carrier) == entry["rank"] == 159
        assert witness_passes(carrier, dual)
        assert entry["chee"] == (carrier == chee)
    assert not carrier_sets
    maps_path = ROOT / 'permutations.json'
    if maps_path.exists():
        normals = linear_normalizer()
        targets = {tuple(e['masks']): frozenset(map(as_block,e['blocks'])) for e in data}
        for p in json.loads(maps_path.read_text(encoding='utf-8')):
            f, inv = p['forward'], p['backward']
            assert all(inv[f[i]] == i and f[inv[i]] == i for i in POINTS)
            assert tuple(f) in normals
            image = frozenset(frozenset(f[i] for i in b) for b in chee)
            assert image == targets.pop(tuple(p['carrier']))
        assert not targets
    original = [frozenset(t) for entry in data if entry["chee"] for t in entry["witness"]]
    replacement = next(frozenset(t) for t in TRIPLES if frozenset(t) not in original
                       and not witness_passes(chee, [*original[:-1], frozenset(t)]))
    assert not witness_passes(chee, [*original[:-1], replacement])
    assert not witness_passes(chee, original[:-1])
    print(f"80 permutations, 143 block orbits, 7 triple orbits and 10,153 pairs checked in {process_time()-start:.3f} CPU s")
    print("All 12 physical duals and rank-159 entries reproduced; two corrupted controls rejected.")
    if maps_path.exists():
        print("All 12 maps belong to the 60-element linear normalizer and carry the published physical point sets to their target.")


if __name__ == "__main__":
    main()
