"""Independent exact controls. Only finite examples, not thresholds on p."""
from fractions import Fraction as F
from itertools import combinations,permutations,product
from math import gcd, floor, ceil, comb
from collections import Counter
import sys
if not __debug__: raise SystemExit('needs assertions')

def rows_to_distances(rows):
    n=len(rows[0])
    assert all(sorted(row)==list(range(n)) for row in rows)
    assert all(len(set(col))==len(rows) for col in zip(*rows))
    dist=Counter()
    for row in rows:
        for i,j in combinations(range(n),2):
            dist[tuple(sorted((row[i],row[j])))] += j-i
    return tuple(dist[e] for e in combinations(range(n),2))

def imbalance(rows):
    s=rows_to_distances(rows)
    k,n=len(rows),len(rows[0])
    assert len(s)==comb(n,2)
    return sum(abs(d-F(k*(n+1),3)) for d in s)

def check4():
    board=[[1,2,0,3],[2,0,3,1]]
    inverse=[[row.index(i) for i in range(4)] for row in board]
    assert inverse==[[2,0,1,3],[1,3,0,2]]
    assert rows_to_distances(board)==(4,2,2,4,4,4)
    assert imbalance(board)==F(16,3) and imbalance(board)/4**3==F(1,12)
    # Both readbacks are Latin. This control isolates the objective.
    assert imbalance(inverse)==F(20,3)
    assert F(32,3)!=imbalance(board)
    try:imbalance([board[0],board[0]])
    except AssertionError:pass
    else:raise AssertionError('repeated column passed')
    print('PASS display 1203 2031: unordered by columns 16/3, normalized 1/12, forward error 20/3')

def finite():
    m=6
    grid=set(product(range(m),repeat=2))
    neg=lambda z:((-z[0])%m,(-z[1])%m)
    def stable(X):return set(map(neg,X))==X
    A=grid-{(0,0)}
    B=grid-{(1,0)}
    assert len(A)==len(B)==35 and stable(A) and not stable(B)
    assert (5,0) in B and neg((5,0)) not in B
    assert all(neg(neg(x))==x for x in A)
    p=5
    T=(1,3)
    assert set(T).isdisjoint({p-z for z in T}) and len(T)*2==p-1
    rows=[(r,j) for r in grid if gcd(*r,m)==1 for j in T]
    symbols=lambda X:list(product(X,T))
    assert (len(rows),len(symbols(grid)),len(symbols(A)))==(48,72,70)
    for u,v,n in [(2,3,72),(24,35,70)]:
        assert F(48,n)==F(u,v)
        assert floor(F(n*u,v))==ceil(F(n*u,v))==48
        assert (floor(F((n+1)*u,v)),ceil(F((n+1)*u,v)))==(48,49)
        assert (n+1)*u not in (48*v,49*v)
    # A label repeated at the fixed point has two ordered off-diagonal aliases.
    padded=sorted(grid)+[(0,0)]
    number=sum(padded[i]==padded[j] for i,j in permutations(range(37),2))
    assert number==2 and F(24*number,3*37**2)==F(16,1369)
    print('PASS sign and alias. Correct 35 labels vs 35 without a mate. Ratio 2/3 and 24/35 at common p=5, dimensions only')
    # Fixed 24/35, with divisibility unlike the illustrative m=6.
    m=24**2
    primitive=sum(gcd(i,j,m)==1 for i,j in product(range(m),repeat=2))
    c=primitive*35//24
    assert (primitive,c)==(221184,322560) and primitive<c<m*m and primitive*35==24*c
    for p in [5,7,11,17]:
        k,n=primitive*((p-1)//2),c*((p-1)//2)
        assert k==floor(F(24*n,35))==ceil(F(24*n,35))
    print('PASS fixed counts with divisibility m=576, B=221184, C=322560')
    # Minimum total contribution just from the fact that distances are integers.
    for p in (5,7):
        k,n=8*((p-1)//2),9*((p-1)//2)
        mid=F(k*(n+1),3)
        lower=comb(n,2)*abs(mid-round(mid))
        cyclic=[[(i+j)%n for j in range(n)] for i in range(k)]
        assert imbalance(cyclic)>=lower
        if p==5:assert lower==51 and lower/n**3>F(1,200)
        else:assert lower==0 and mid==224
    print('PASS p=5 early bound for all 16x18 rectangles, p=7 has integral target only')

def profiles():
    # The 3x9 raw layout test uses two profiles. A draw controls the whole row.
    # Keep its zero-weight copies explicit to test the common distribution.
    base=(6,2,4)
    symbols=[(i,j) for j in base for i in (2,1,0)]
    labels=list(product(range(3),(0,1)))
    cols=[0,2]
    def pos(mult,id,bit):
        def arg(i):
            a,t=symbols[i]
            u=F(2*min(mult*t%7,-mult*t%7),7)
            score=(u+(a==1))/2 if id==(1,1) else u
            return score,(-i if bit else i)
        order=sorted(range(9),key=arg)
        return [order.index(i) for i in range(9)]
    def dist(j,w):
        v=pos(j,*w)
        return abs(v[cols[0]]-v[cols[1]])
    def variance(pairs):
        assert sum(w for x,w in pairs)==1
        a=sum(x*w for x,w in pairs)
        return a,sum((x-a)**2*w for x,w in pairs)
    law={(i,s):F(q,6) for i,q in [((1,0),1),((1,1),2)] for s in (0,1)}
    uniform={o:F(1,12) for o in product(labels,(0,1))}
    padded={o:law.get(o,F(0)) for o in uniform}
    def one(freq,j):return variance([(dist(j,o),w) for o,w in freq.items()])
    for j in base:
        assert one(law,j)==one(padded,j)==(F(4,3),F(2,9))
        assert one(uniform,j)==(F(11,6),F(5,36))
    p0=((0,0),0)
    p1=((1,0),0)
    assert pos(4,*p0)==pos(4,*p1) and padded[p0]==0 and law[p1]==F(1,6)
    total=variance([(sum(dist(j,o) for j,o in zip(base,(x,y,z))),a*b*c)
                for (x,a),(y,b),(z,c) in product(law.items(),repeat=3)])
    same=variance([(sum(dist(j,x) for j in base),a) for x,a in law.items()])
    assert total==(4,F(2,3)) and same==(4,F(2))
    # Uniform sampling over *distinct active maps* also changes the true second moment.
    assert one({o:F(1,4) for o in law},4)==(F(3,2),F(1,4))
    print('PASS row variance actual 2/9 vs uniform over padded indices 5/36, uniform active 1/4. Independent rows 2/3 vs one shared draw 2')

if __name__=='__main__':check4();finite();profiles()
