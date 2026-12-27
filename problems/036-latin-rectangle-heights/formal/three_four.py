"""No first-row normalization. All 13,824 labeled triples, positions first."""
from collections import Counter
from itertools import permutations, product
from fractions import Fraction

assert __debug__
I=range(4)
D=tuple((i,j) for i in I for j in I if i<j)
H=[Counter(), Counter()]
W={}
for P in product(permutations(I),repeat=3):
    ys=[sum(abs(r[x]-r[y]) for r in P)-5 for x,y in D]
    cost=sum(map(abs,ys))
    assert sum(ys)==0 and cost%2==0 and cost>=2
    assert any(t%2 for t in ys)
    H[0][cost]+=1
    W.setdefault((0,cost),(P,ys))
    if all(len(set(vals))==3 for vals in zip(*P)):
        omit=[6-sum(vals) for vals in zip(*P)]
        assert sorted(omit)==list(I)
        residual=[sum(t for t,edge in zip(ys,D) if x in edge) for x in I]
        assert residual==[-1 if m in (0,3) else 1 for m in omit]
        assert all((t+5-omit[x]-omit[y])%2==0 for t,(x,y) in zip(ys,D))
        assert cost>=4
        H[1][cost]+=1
        W.setdefault((1,cost),(P,ys))
assert [sum(c.values()) for c in H]==[13824,576]
assert [min(c) for c in H]==[2,4]
for z in (0,1):
    c=min(H[z])
    P,ys=W[z,c]
    L=tuple(tuple(r.index(x) for x in I) for r in P)
    assert all(L[i][P[i][x]]==x for i in range(3) for x in I)
    assert all(len(set(col))==3 for col in zip(*L))==bool(z)
    print("any" if not z else "Latin",sorted(H[z].items()),L,ys,Fraction(c,64))
assert Fraction(2,64)<Fraction(4,64)
print("PASS labeled 3x4 raw < Latin; parity, row sums and inverse positions")
