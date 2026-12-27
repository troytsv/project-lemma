"""Direct tests for the two separation assumptions. No calls to the prover."""
from itertools import product
from collections import Counter
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("assertions required")
runpy.run_path(str(ROOT / "assist/control/fibres_lit.py"),run_name="__main__")
A = {1,2,3,6}
T = {0,1,3,4}
# i+3j encodes (i,j), i,j in 0,1,2.
def add(x,y):
    return ((x%3+y%3)%3)+3*((x//3+y//3)%3)
def rows(Z):
    return {add(z,u) for z in Z for u in A}
def sums(R):
    return Counter(add(r,t) for r,t in product(R,T))
def faults(R):
    return {(x,y,z) for x,y,z in product(R,repeat=3)
            if add(x,z)==add(y,y) and (x!=y or y!=z)}

assert not faults(T)
one = rows([0])
assert one==A and not faults(one) and len(sums(one))==8 and set(sums(one).values())=={2}
assert set(range(9))-set(sums(one))=={8}
print("one cross",sorted(one),"sums", sorted(sums(one)), "all double")
overlap = rows([0,1])
assert {1,0,2}<=overlap and (1,0,2) in faults(overlap)
assert len(overlap)==7 and len(sums(overlap))==9
print("same coset 0,a",sorted(overlap),"sums", sorted(sums(overlap)), "witness a,0,-a")
# Every distinct pair of centers in one coset fails. The quotient is a singleton.
cases=Counter()
for x in range(9):
    for y in range(x+1,9):
        R=rows([x,y])
        assert faults(R)
        cases[len(R),len(sums(R))]+=1
assert cases==Counter({(7,9):18,(6,9):18}), cases
print("pairs in one coset",sorted(cases.items()))
# Fixed representatives in different cosets. An unconstrained map may collapse both.
# Third coordinate has modulus 3. The first two encode H as above.
Z={(0,0),(0,1)}
def projected_rows(c):
    return {(add(c[x][0],u),c[x][1]) for x in Z for u in A}
good={x:(1,x[1]) for x in Z}
bad={x:(1,0) for x in Z}
assert len(projected_rows(good))==8 and len(projected_rows(bad))==4
print("coset-preserving vs collapsing map",len(projected_rows(good)),len(projected_rows(bad)))
# A single generator taken twice no longer gives a plane.
square={0,1,add(1,1)}
assert len(square)==3 and (0,1,2) in faults(square)
print("axis b=a",sorted(square),"witness 0,a,2a")
