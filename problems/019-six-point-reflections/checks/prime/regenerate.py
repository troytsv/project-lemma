"""Witness generator. Acceptance depends on the independent Lean checks in ResidueScan."""
from itertools import product, permutations
from math import isqrt
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"
source = FORMAL / 'FiveData.lean'
integer_rows = [tuple(map(int, re.findall(r'\d+', line))) for line in source.read_text(encoding="utf8").splitlines()
                if line.strip().startswith('[0,')]
assert len(integer_rows) == 144
inventory = json.loads((HERE / 'inventory.json').read_bytes())['primes']
reps = json.loads((HERE / 'reps.json').read_bytes())
tight = json.loads((HERE / 'bases.json').read_bytes())


def normalized_images(rows, p):
    out = {}
    for i, row in enumerate(rows):
        for a,b in permutations(row, 2):
            d = pow(b-a, -1, p)
            t = (-d*a) % p
            out[tuple(sorted((t+d*x) % p for x in row))] = (i*p+t)*p+d
    return out


def key_for(points, p, images):
    a,b = points[:2]
    d = pow(b-a, -1, p)
    key = images[tuple(sorted((x-a)*d % p for x in points))]
    i, r = divmod(key,p*p)
    t, step = divmod(r,p)
    return (i*p+(a+(b-a)*t)%p)*p+(b-a)*step%p


def valid(xs, p, cap):
    return (len(set(xs)) == len(xs)
            and all((2*x-y)%p not in xs for x,y in permutations(xs,2))
            and len({(2*x-y)%p for x,y in product(xs,repeat=2)}) <= cap)


def encode(keys):
    assert all(0 <= k < 2**24 for k in keys)
    return sum(key << (24*i) for i,key in enumerate(keys))


def packet(row):
    p = row['p']
    winners = reps.get(str(p), reps['71'])
    pool = [v['set'] for v in row['smallBasePacket']] if p < 83 else tight
    images5 = normalized_images(pool,p)
    images6 = normalized_images(winners,p)
    pairs, keys = [], []
    covered = 0
    if p < 83:
        for x in range(p):
            words = []
            for lead in ([0,1,3,x],[0,1,x,(x+2)%p]):
                entries = []
                for y in range(p):
                    b = lead+[y]
                    if valid(b,p,21):
                        entries.append(key_for(b,p,images5))
                        covered += 1
                    else:
                        entries.append(0)
                words.append(encode(entries))
            pairs.append(f'({words[0]}, {words[1]})')
    else:
        keys = [key_for(b,p,images5) for b in integer_rows]
        covered = len(keys)
    rows = []
    wins = 0
    for b in pool:
        assert valid(b,p,21)
        lookups = []
        for z in range(p):
            xs = b+[z]
            if valid(xs,p,row['minimum']):
                lookups.append(key_for(xs,p,images6))
                wins += 1
            else:
                lookups.append(0)
        rows.append(f'({b}, {encode(lookups)})')
    join = ',\n  '.join
    lines = [f'def bases{p} : Pool := [\n  {join(rows)}]',
             f'def charts{p} : List (ℕ × ℕ) := [\n  {join(pairs)}]',
             f'def known{p} : List ℕ := {keys}',
             f'theorem valid{p} : valid {p} bases{p} charts{p} known{p} = true := by\n  decide +kernel',
             f'theorem checked{p} : Checked {p} := ⟨bases{p},charts{p},known{p},valid{p}⟩']
    generated = ('import ResidueScan\n\nnamespace Scan019\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
        +'\n\n'.join(lines)+'\nend Scan019\n')
    assert (FORMAL/f'Scan{p}.lean').read_text(encoding='utf8') == generated, p
    return dict(p=p,bases=len(pool),chart_or_catalogue_hits=covered,extensions=len(pool)*p,
                winning_extensions=wins)


def main():
    counts = [packet(row) for row in inventory if 29 <= row["p"] <= 216]
    primes = [p for p in range(29, 217) if all(p % d for d in range(2, isqrt(p) + 1))]
    total = sum(row["extensions"] for row in counts)
    evidence = json.loads((HERE / "packet-counts.json").read_bytes())
    assert [row["p"] for row in counts] == primes
    assert counts == evidence and len(counts) == 38 and total == 316371
    print("Matched all 38 generated packets and 316,371 sixth-point checks.")
