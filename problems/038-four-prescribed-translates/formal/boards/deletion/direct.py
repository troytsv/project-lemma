"""Physical checks independent of Lean and the missing-column proof."""
from pathlib import Path
from collections import Counter
from itertools import permutations,product,combinations
import runpy

if not __debug__:raise RuntimeError("assertions required")
R=Path(__file__).resolve().parent
runpy.run_path(str(R/"assist/physical/physical.py"),run_name="__main__")

# Reconstruct the actual coordinates of the two imported finite inputs.
square={(0,0),(0,1),(1,0),(1,1)}
good={(0,0),(0,1),(1,2),(2,2)}
A,B=(0,1,0),(1,0,0)
T={(*x,0) for x in square}
def plus(x,y):
    return ((x[0]+y[0])%3,(x[1]+y[1])%3,x[2]+y[2])
def minus(x,y):
    return plus(x,tuple(-v for v in y))
def cross(c):
    return {op(c,d) for op,d in product((plus,minus),(A,B))}
def keep(S):
    return set().union(*(cross(c) for c in {minus(x,A) for x in S} if cross(c)<=S))
def outputs(S,T):
    return Counter(plus(x,t) for x in S for t in T)
def free(S):
    doubles={}
    for y in S:
        assert plus(y,y) not in doubles # these controls have no two-torsion
        doubles[plus(y,y)]=y
    return all(plus(x,z) not in doubles for x,z in combinations(S,2))

assert free(T)
for r in (0,1,2,6,11,40):
    W={(*x,3**i) for x in good for i in range(r)}
    D={(*x,3**r) for x in square}
    S=W|D
    assert len(S)==4*(r+1) and free(S)
    assert len(outputs(S,T))==2*len(S)+1
    assert keep(S)==W==keep(W)
    assert all(m==2 for m in outputs(W,T).values())
    assert len(outputs(W,T))==2*len(W)
    if r<=2:
        E=[set(u) for k in range(len(S)+1) for u in combinations(S,k)
            if len(outputs(u,T))==2*k]
        assert W in E and len(E)==2**r and all(u<=W for u in E)
    assert all(keep(S-{x})==W for x in D)
    if r:
        x=min(W)
        assert keep(S-{x})=={y for y in W if y[2]!=x[2]}
        # Candidate centers from S itself, or the row count alone, are unsound.
        assert not any(cross(c)<=W for c in W)
        assert len(outputs(set(list(W)[:1]),T))==4
print("literal powers 0,1,2,6,11,40; T fixed; exact greatest and 4 mandatory deletions")

# At one output simulate every possible set of active columns for 5 shifts.
cols=set(range(5))
counts=Counter()
for v in product((0,1),repeat=5):
    active={i for i in cols if v[i]}
    j=len(active)
    lost=0
    for i in cols:
        U=cols-{i}
        once=sum(not (active&(U-{k})) for k in U)
        assert 2<=len(active&U)+once
        lost+=once
    assert 6<=2*j+lost
    assert lost==2*sum(not active.intersection(V) for V in combinations(cols,3))
    if j==2:assert 6>2*j+lost//2
    counts[j,lost]+=1
assert counts=={(0,20):1,(1,8):5,(2,2):10,(3,0):10,(4,0):5,(5,0):1}
print("ordered erasures 32 hit patterns",sorted(counts.items()))
# Neither input's progression condition may be omitted by itself.
def plus3(x,y):return tuple((u+v)%3 for u,v in zip(x,y,strict=True))
def has_line(U):
    return any(plus3(x,z)==plus3(y,y) for x,y,z in permutations(U,3))
def original(S,T):
    return len(S),len(T),len({plus3(x,t) for x,t in product(S,T)}),has_line(S),has_line(T)
bad={(0,1),(1,0),(1,1),(1,2),(2,1)}
full={(*x,0) for x in product(range(3),repeat=2)}
binary=T|{(0,0,1)}
assert original(square,bad)==(4,5,8,False,True)
assert original(full,binary)==(9,5,18,True,False)
print("remove only one Free condition",original(square,bad),original(full,binary))
