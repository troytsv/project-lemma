"""Literal finite tests independent of Lean and the certificate recursion."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("assertions must be enabled")

def find(groups,possible):
    return next((J for n in range(1,len(groups)+1) for J in combinations(groups,n) if possible(J)),None)

def cover(targets,f,weights):
    assert weights.keys()==f.keys() and all(x>=0 for x in weights.values())
    assert all(sum(a for i,a in weights.items() if x in f[i])>=1 for x in targets)
    m=len(targets)
    picked=find(f,lambda J:all(any(p in f[i] for i in J) for p in targets))
    assert picked
    R,L=len(picked),sum(weights.values())
    assert 21*R<=20*L+4*m
    return R,L,max(len(v & targets) for v in f.values())

def fails(f):
    try:
        f()
    except AssertionError:
        return
    raise AssertionError("bad schedule or weights accepted")

# Seven cyclic triples. A pair determines its unique triple, and triples meet once.
X=set(range(7))
line={i:{i,(i+1)%7,(i+3)%7} for i in X}
assert all(sum({x,y}<=T for T in line.values())==1 for x,y in combinations(X,2))
assert all(len(a&b)==1 for a,b in combinations(line.values(),2))
F={i:X-line[i] for i in X}
x={i:Q(1,4) for i in X}
assert cover(X,F,x)==(3,Q(7,4),4)
assert all(len(F[i]|F[j])==6 for i,j in combinations(F,2))
assert all(sum(int(p in f) for f in F.values())==4 for p in X)
# Reduction in mass, sign violation, repeated original IDs with exterior noise.
fails(lambda:cover(X,F,{**x,0:Q(1,5)}))
fails(lambda:cover(X,{**F,7:set()},{**x,7:Q(-1,4)}))
G={**F,7:F[1],8:{9}}
assert cover(X,G,{**x,1:Q(1,8),7:Q(1,8),8:0})==(3,Q(7,4),4)
assert cover(X,{**F,7:X},{**x,7:0})==(1,Q(7,4),7)
for q in [1,2,3]:
    Y=[(x,j) for x in X for j in range(q)]
    e=[{y for y in Y if y[0] in s} for s in F.values()]
    assert all(len(E)==4*q for E in e)
    assert all(sum(y in E for E in e)==4 for y in Y)
    assert 7*(4*q)*len(find(Y,lambda J: all(E.intersection(J) for E in e)))==12*len(Y)
print("PASS two optima at seven, exact clones, repeated/ext/zero, signs and loads")
# Complete triple system, maximum degree six, so the 12/7 unrestricted extension fails.
V=set(range(5))
T={frozenset(t) for t in combinations(V,3)}
I={j:{t for t in T if j in t} for j in V}
R,L,d=cover(T,I,{i:Q(1,3) for i in V})
assert (R,L,d)==(3,Q(5,3),6) and 7*R>12*L
print('rank six',R,L,'violates ratio, respects affine')
# A point of the 13-person test need not be in every block. Test every group directly.
P=set(range(13))
A={i:E|(P-X) for i,E in line.items()}
A.update({7+i:X|{7+2*i,8+2*i} for i in range(3)})
def uncovered(M):
    assert all(B<=P and len(B)==9 for B in M.values())
    return [U for U in combinations(P,4) if not any(set(U)<=B for B in M.values())]
assert comb(len(P),4)==715 and not uncovered(A)
assert [sum(i in B for B in A.values()) for i in sorted(P)]==[6]*7+[8]*6
nine={i:A[i] for i in range(9)}
assert len(uncovered(nine))==56
assert len(uncovered({**nine,9:nine[8]}))==56
fails(lambda: uncovered({**nine,9:X|{12,13}}))
def complement(M):
    return {p:{j for j,B in M.items() if p not in B} for p in P}
assert cover(set(A),complement(A),{i:Q(1,4) for i in P})==(5,Q(13,4),4)
assert cover(set(nine),complement(nine),{i:Q(1,4) for i in P})[0]==4
print('PASS 715 covered, 56 misses after loss or repetition, first',uncovered(nine)[0],'omitted-set optima 5 and 4')
# Residual rows after deleting one four-set. Undischarged quarter-pairs cannot keep the old tags.
rem=X-F[0]
res=[F[i]&rem for i in X if i!=0]
assert all(res.count(set(pair))==2 for pair in combinations(rem,2))
assert 6*(2+9*Q(1,4)+9*Q(1,16)/(4*Q(3,4)))==Q(213,8)<Q(111,4)
assert 3*(2+Q(29,2)*Q(1,2))==Q(111,4)
print('PASS strict-cap neighbor, restricted quarter-pairs cost 213/8, resparsified half-pairs cost 111/4')


# Disjoint copies have distinct columns and four occurrences per point.
# Use the actual bit-vector ordering of the formal witness here.
tile={i:{j for j in X if ((i+1)&(j+1)).bit_count()%2} for i in X}
assert cover(X,tile,x)==(3,Q(7,4),4)
for q in [1,2]:
    U={(c,j) for c in range(q) for j in X}
    H={(c,i):{(c,j) for j in tile[i]} for c,i in U}
    assert len({frozenset(v) for v in H.values()})==len(U)==7*q
    assert all(sum(p in B for B in H.values())==4 for p in U)
    assert cover(U,H,{i:Q(1,4) for i in U})==(3*q,Q(7*q,4),4)
    assert all(len(B)==4 for B in H.values())
    damaged={**H,(0,0):H[0,1]}
    assert len({frozenset(v) for v in damaged.values()})==len(U)-1
    fails(lambda:cover(U,damaged,{i:Q(1,4) for i in U}))
# Equality on the three current points. Lowering the point allowance fails.
assert 21*2 == 3*Q(19,4)+3*Q(37,4) > 3*Q(19,5)+3*Q(37,4)
print("PASS regular copies, changed label and point allowance")
