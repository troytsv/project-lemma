"""Check actual labels through rank and window steps, independently of the Lean proofs.

Small balanced profiles, not the size-cutoff maps. No floating-point arithmetic.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions required")


def shortcut():
    # Actual dot products with z=(1,0). The negative representative is
    # 2/3, which is congruent to -1/3 but positive in this implementation.
    rows=[b for b in product(range(3),repeat=2) if gcd(*b,3)==1]
    def cut(b,j):
        h=(3*j+5*b[0])%15
        return 4*min(h,15-h)<=15
    counts=[(sum(cut(b,j) for j in (1,2)),sum(cut(b,j) for j in (1,2,3,4))) for b in rows]
    assert Counter(counts)==Counter({(1,2):2,(0,2):3,(2,2):3})
    assert 2*sum(u for u,v in counts)==sum(v for u,v in counts)==16
    assert sum(2*u!=v for u,v in counts)==6
    # A zero-score atom at the exterior boundary. For m=10, p=5 use
    # b=(8,1), z=(1,0), j=x=1. The empirical cut must not be clamped.
    z=Q(1,5)+Q(8,10)
    assert gcd(8,1,10)==1 and z==1
    hit=lambda v: 2*min(z%1,1-z%1)<=v
    assert not hit(-1) and hit(max(0,min(-1,1))) and hit(0)
    print("p=5 actual primitive rows 8/16, 6 separate failures, clamped empirical zero rejected")


def run():
    m, p = 3, 29
    L = [(a, b) for a, b in product(range(m), repeat=2) if gcd(a, b, m) == 1]
    T = [p-i if i % 3 == 0 else i for i in range(1, p//2+1)]
    assert sorted(T + [p-i for i in T]) == list(range(1, p))
    # Duplicate the origin. Give the two copies opposite slopes.
    images = list(product(range(m), repeat=2)) + [(0, 0)]
    signs = [1 if a*b == 0 else -1 for a,b in images[:-1]] + [-1]
    assert sum(signs) == 0
    for i,(a,b) in enumerate(images[:-1]):
        assert signs[images.index((-a % m, -b % m))] == signs[i]
    B, C = len(L), len(images)
    rows = list(product(L,T))[::-1]
    symbols = list(product(range(C),T))
    k, n = len(rows), len(symbols)
    assert (B,C,k,n) == (8,10,112,140)
    # F(t) = t + tilt*min(t,1-t). Both signs have the same slope bound.
    def ref(row,label):
        (a,b),j = row
        h,x = label
        u,v = images[h]
        z = (Q(j*x,p)+Q(a*u+b*v,m)) % 1
        f = 2*min(z,1-z)
        e = Q(signs[h],8)
        y = f/(1+e) if 2*f <= 1+e else (f-e)/(1-e)
        assert 0 <= y <= 1 and y+e*min(y,1-y)==f
        return n*y
    slope = Q(B,C)*Q(9,8)
    assert slope == Q(9,10)
    Z = [[ref(r,x) for x in symbols] for r in rows]
    rank, D, ties, max_tie = [], Q(0), 0, 0
    for i,z in enumerate(Z):
        order = sorted(range(n),key=lambda x:(z[x],x if i%2 else -x))
        opposite = sorted(range(n),key=lambda x:(z[x],-x if i%2 else x))
        multiplicity = Counter(z)
        before, total = {}, 0
        for v in sorted(multiplicity):
            before[v] = total
            total += multiplicity[v]
        assert total == n and max(multiplicity.values()) <= C
        max_tie = max(max_tie,max(multiplicity.values()))
        pos = [None]*n
        for priority in (order, opposite):
            for j,x in enumerate(priority):
                assert before[z[x]] <= j < before[z[x]]+multiplicity[z[x]]
                assert abs(Q(2*j+1,2)-z[x]) <= 3*C
                if priority is order:
                    pos[x]=j
                    D=max(D,abs(Q(2*j+1,2)-z[x]))
                elif j != pos[x]:
                    ties += 1
        assert sorted(pos)==list(range(n))
        rank.append(pos)
    assert ties and any(z[0] != z[-len(T)] for z in Z)
    # Swapping the first and last label of one realized row is still a
    # permutation. It violates the strict-key implication and the safe error bound.
    bad = list(rank[0])
    i,j = bad.index(0),bad.index(n-1)
    bad[i],bad[j] = bad[j],bad[i]
    assert sorted(bad)==list(range(n)) and Z[0][i] < Z[0][j] and bad[j] < bad[i]
    assert abs(Q(2*bad[i]+1,2)-Z[0][i]) > 3*C
    # Count every half-open window, including empty, beyond-right and
    # edge-touching ones. Use integer prices in the quadratic loop.
    bill = 4*B+2*slope*D
    assert bill+10*slope < k
    tested = 0
    for x in range(n):
        refcol = sorted(z[x] for z in Z)
        col = Counter(y[x] for y in rank)
        prefix = [0]
        cuts = range(n+3)
        for a in cuts:
            if a:
                prefix.append(prefix[-1]+col[a-1])
        lo=[bisect_right(refcol,a-D) for a in cuts]
        hi=[bisect_right(refcol,b+D) for b in cuts]
        prices=[int(bill+slope*d) for d in cuts]
        for a in cuts:
            for b in range(a,n+3):
                hits=prefix[b]-prefix[a]
                assert hits <= hi[b]-lo[a] <= prices[b-a]
                tested+=1
    assert tested==n*(n+3)*(n+4)//2
    print(f"{k} rows, {n} labels, {ties} changed ranks, largest tie {max_tie}, D={D}")
    print(f"{tested} full windows passed, slope {slope}, bill {bill}, reversed extremes rejected")


if __name__=="__main__":
    shortcut()
    run()
