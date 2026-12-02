"""Check the paper's short physical witness and affine equivalences directly."""
import json
from collections import Counter
from pathlib import Path

POINTS = range(16)
TURN = (0, 8, 9, 1, 11, 3, 2, 10, 15, 7, 6, 14, 4, 12, 13, 5)
STARTERS = ((0, 2, 3, 4, 5, 9, 15), (0, 1, 2, 4, 5, 10, 15))
PAIRS = ((1, 3), (2, 4), (3, 4), (1, 6), (4, 9))


def turn(x, steps):
    for _ in range(steps):
        x = TURN[x]
    return x


def orbit(family):
    return {frozenset(turn(x, i) ^ displacement for x in seed)
            for seed in family for i in range(5) for displacement in POINTS}


def incidence(witness, blocks):
    return Counter(sum(triple <= block for triple in witness) for block in blocks)


def binary_sums(basis):
    values = [0]
    for v in basis:
        values += [x ^ v for x in values]
    assert len(set(values)) == 16
    return values


def main():
    host = orbit(STARTERS)
    witness = {frozenset((0, turn(a, i), turn(b, i))) for a, b in PAIRS for i in range(5)}
    assert len(witness) == 25 and len(host) == 160
    assert incidence(witness, host) == {0: 90, 2: 20, 4: 45, 6: 5}
    through_zero = {block for block in host if 0 in block}
    mask = lambda b: sum(1 << x for x in b)
    representatives = sorted({min(mask(turn(x, i) for x in b) for i in range(5)) for b in through_zero})
    assert [sum(mask(t) & v == mask(t) for t in witness) for v in representatives] == [
        2, 4, 4, 6, 2, 2, 4, 4, 4, 4, 4, 4, 2, 4]
    damaged = set(witness)
    damaged.remove(frozenset((0, 1, 3)))
    damaged.add(frozenset((0, 1, 2)))
    assert len(damaged) == 25 and any(v % 2 for v in incidence(damaged, host))
    originals = binary_sums([turn(1, j) for j in range(4)])
    images = set()
    for v in range(1, 16):
        for power in range(1, 5):
            values = binary_sums([turn(v, power*j) for j in range(4)])
            m = dict(zip(originals, values))
            assert all(m[TURN[x]] == turn(m[x], power) for x in POINTS)
            assert all(m[x ^ y] == m[x] ^ m[y] for x in POINTS for y in POINTS)
            images.add(frozenset(mask(m[x] for x in b) for b in host))
    entries = json.loads(Path(__file__).with_name("duals.json").read_bytes())
    assert images == {frozenset(entry["blocks"]) for entry in entries} and len(images) == 12
    print("25-triple certificate, its 14 orbit counts and corruption control passed.")
    print("60 explicit linear maps give all 12 labelled designs in one isomorphism class.")


if __name__ == "__main__":
    main()
