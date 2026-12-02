"""Reconstruct the scale-37 upper cover, both bordering examples and the finite cutoff."""
import json
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path


def check_pairs(blocks, order, capacity):
    assert all(len(block) <= capacity for block in blocks)
    pairs = {pair for block in blocks for pair in combinations(sorted(block), 2)}
    assert len(pairs) == comb(order, 2)


# Problem 002, family/common-support.json, scale-three and scale-seven columns.
types = [
    (401,2,4),(1110,3,8),(1334,0,1),(2188,2,4),(3585,2,4),
    (4632,2,4),(6434,1,2),(6465,0,1),(6472,0,1),(6496,2,3),
    (8235,3,8),(8964,2,4),(13440,2,4),(14656,0,1),(17120,3,7),
    (17672,2,4),(19074,0,1),(20485,2,4),(21122,0,1),(26640,2,4),
]
points = [mask for mask,three,seven in types for _ in range(10*three+seven)]
assert len(points) == 370
assert all(a & b for a,b in combinations(points, 2))
points = points[6:]
blocks = [{i for i,mask in enumerate(points) if mask & (1 << j)} for j in range(15)]
for block in blocks:
    assert len(block) <= 111
    block.update(sorted(set(range(364)) - block)[:111-len(block)])
assert all(len(block) == 111 for block in blocks) and len(set(map(frozenset,blocks))) == 15
check_pairs(blocks, 364, 111)

data = json.loads(Path(__file__).with_name('seeds.json').read_bytes())
multiplicity = [x+4*y for x,y in zip(data['rows'][6],data['step'])]
points = [mask for mask,w in zip(data['masks'],multiplicity) for _ in range(w)]
assert len(points) == 363
check_pairs([{i for i,mask in enumerate(points) if mask & (1 << j)}
             for j in range(14)], 363, 111)

assert (21*364 + 9*((4*111-364)%3),69*111) == (7662,7659)
exceptional = {1,2,6,7,11,14,15,18,19}
maximum_remainder = 6
stop = 111*maximum_remainder//5+1
unresolved = [k for k in range(7,stop) if k%21 in exceptional
              and Fraction(23*k//7,k) < Fraction(364,111)]
residual = [k for k in unresolved if all(
    t%k != 0 or (t//k)*(23*k//7) != 23*t//7 for t in unresolved if t>k)]
assert residual == [15,19,23,27,36,40,44,48,61,65,69,86,90]
print('Verified all 66,066 pairs in fifteen size-111 blocks and all 65,703 pairs on 363 points in fourteen blocks.')
print(f'Price 7662 > 7659; residual capacities {residual}.')
