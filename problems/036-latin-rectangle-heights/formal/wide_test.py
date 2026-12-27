"""Literal integer and rational controls. No Lean or build imports."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import gcd, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def check_rows(rows):
    k,n=len(rows),len(rows[0])
    assert all(sorted(r)==list(range(n)) for r in rows)
    return all(len(set(c))==k for c in zip(*rows))

def pos(rows):
    return tuple(tuple(r.index(x) for x in range(len(r))) for r in rows)

def score(rows):
    """Three times unordered imbalance directly in the displayed rows."""
    k,n=len(rows),len(rows[0])
    s=sum(abs(3*sum(abs(r.index(x)-r.index(y)) for r in rows)-k*(n+1))
          for x,y in combinations(range(n),2))
    p=pos(rows)
    ordered=sum(abs(sum(3*abs(r[x]-r[y]) for r in p)-k*(n+1))
                for x in range(n) for y in range(n) if x!=y)
    assert ordered==2*s
    return s

def boundary():
    accepts=lambda k,n,q: k>=2 and q>=2 and q*k<=(q-1)*(n-1)
    assert accepts(2,5,2) and not accepts(2,4,2)
    assert accepts(3,7,2) and not accepts(3,6,2)
    assert accepts(4,7,3) and not accepts(4,7,2)
    assert not accepts(4,6,3) and not accepts(1,3,2) and not accepts(2,5,1)
    k=2**51
    n=2*k+1
    s=isqrt(n)+1
    w=2**18*2**2*s
    assert accepts(k,n,2) and n<4*k+2 and n*n<k**3
    assert 4*w<=n<=s*s<=4*n and 2**46*2**4<k
    A=tuple(tuple(2*(j+i)%7 for j in range(7)) for i in range(3))
    assert check_rows(A) and check_rows(pos(A))
    print("edge 3x7",A,"positions",pos(A),"3I:",score(A),"inverted:",score(pos(A)))
    assert (score(A),score(pos(A)))==(156,132)
    def contributions(B):
        return tuple(sum(abs(sum(abs(r.index(x)-r.index(y)) for r in B)-8)
                         for x,y in combinations(range(7),2)
                         if abs(B[0].index(x)-B[0].index(y))==d) for d in range(1,7))
    assert contributions(A)==(20,11,7,9,5,0) and contributions(pos(A))==(20,6,9,7,2,0)
    assert 3<=(4-1)*(2-1) and not accepts(3,2,4) and 3>2  # missing q on the left
    print("contributions",contributions(A),contributions(pos(A)))
    print("eligible",k,n,s,w,"ratio to k n^3",F(2**46*2**4,k))

def strip(n,w):
    assert n>=4*w and w>=1
    b=n//w-1
    return [tuple(range(i*w,i*w+w if i<b else n)) for i in range(b+1)]

def physical(n,w,u):
    """Execute actual swaps on columns independently of the three intervals."""
    bins=strip(n,w)
    p=list(range(n))
    for B in bins[1:-1]:
        for a in range(w//2):
            if u<w-1-2*a:
                right,left=B[0]+a,B[0]-1-a
                assert p[left]==left and p[right]==right
                p[left],p[right]=right,left
    assert all(p[p[j]]==j for j in range(n))
    return tuple(next(d for d,B in enumerate(bins) if p[j] in B) for j in range(n))

def geometry(n,w):
    bins=strip(n,w)
    C=[B[0]+B[-1] for B in bins] # doubled centers
    placements=[physical(n,w,u) for u in range(2*w)]
    for u,assignment in enumerate(placements):
        h=max(0,w-u)//2
        for d,B in enumerate(bins):
            l,r=B[0],B[-1]+1
            L=h if 0<d<len(bins)-1 else 0
            R=h if d+1<len(bins)-1 else 0
            T=(*range(l-L,l),*range(l+L,r-R),*range(r,r+R))
            assert len(T)==len(B) and tuple(p for p in range(n) if assignment[p]==d)==T
            assert all(abs(C[d]-2*p)<=4*w for p in T)
    bias=[sum(C[t[p]]-2*p for t in placements) for p in range(n)]
    assert all(z==0 for z in bias[w:(len(bins)-2)*w])
    assert sum(abs(z) for z in bias)<=2*len(placements)*12*w*w
    if (n,w)==(19,4):
        print("n=19 w=4 by cutoff",{p:tuple(z[p] for z in placements) for p in (0,4,7,11,12)})
        assert bias[0]!=0 and bias[12]!=0
        assert tuple(z[4] for z in placements)==(0,)*3+(1,)*5
        assert tuple(z[7] for z in placements)==(2,)*3+(1,)*5
        assert all((z[11],z[12])==(2,3) for z in placements)
    return len(placements)

def try_color(rows,w,dirs):
    """Choose a coloring by direct backtracking, not weighted Hall."""
    k,n=len(rows),len(rows[0])
    bins=strip(n,w)
    destinations=[physical(n,w,u) for u in dirs]
    filled=[[] for _ in range(k)]
    for d,B in enumerate(bins):
        labels=[tuple(x for p,x in enumerate(rows[i]) if destinations[i][p]==d)
                for i in range(k)]
        assert all(len(t)==len(B) for t in labels)
        if max(Counter(x for t in labels for x in t).values())>len(B):
            return None
        def paint(i):
            if i==k: return True
            for seq in permutations(labels[i]):
                if all(seq[t] not in (filled[j][c] for j in range(i)) for t,c in enumerate(B)):
                    filled[i].extend(seq)
                    if paint(i+1): return True
                    del filled[i][-len(seq):]
            return False
        assert paint(0)
    assert check_rows(filled)
    return tuple(tuple(row) for row in filled)

def pilot(rows,w):
    k,n=len(rows),len(rows[0])
    a=list(product(range(2*w),repeat=k))
    feasible=[(u,try_color(rows,w,u)) for u in a]
    good=[(u,t) for u,t in feasible if t is not None]
    print("setup",rows,"3I",score(rows),"good",len(good),"/",len(a),
          "common",sum(len(set(u))==1 for u,t in good),"first",good[:1])
    return good

def conditional(m,n,x,anchor):
    # Independently sort (rank,label), including ties, for one conditioned path.
    assert 1<=m and 0<=x<n  # only the conditional mean, no spacing hypothesis
    W=[*range(0,m,2),*reversed(range(1,m,2))]
    paths=[tuple(W[(u+j*v)%m] for j in range(m)) for u in range(m)
           for v in range(m) if gcd(m,v)==1]
    fixed=paths[anchor]
    totals=[0]*m
    trials=0
    for options in product(paths,repeat=n-1):
        complete=(*options[:x],fixed,*options[x:])
        for j in range(m):
            r=sorted(range(n),key=lambda z:(complete[z][j],z))
            t=sum(complete[z][j]<fixed[j]+(z<x) for z in range(n) if z!=x)
            assert t==r.index(x)
            totals[j]+=t
        trials+=1
    assert trials==len(paths)**(n-1)
    assert [F(z,trials) for z in totals]==[F((n-1)*r+x,m) for r in fixed]
    print("actual ranks",m,n,x,anchor,trials,totals)

def moment_and_variance():
    def pair(t):
        # Half each at 0 and t. Scale is s=1.
        return F(2+2**t,4)+F(1,4*2**t), 1+9*F(t*t,4)
    assert pair(1)==(F(9,8),F(13,4))
    assert pair(10)[0]>pair(10)[1] # removing the range hypothesis
    def pal(pos,sign):
        a=[]
        for z in ((-1,1,0),(1,-1,0)): # positions in [0,1],[2], twice centered
            d=sum(c*z[p] for c,p in zip(sign,pos,strict=True))
            a.append(d*d)
        return F(sum(a),4*len(a)), 2*len(pos)*F(1,2)**2
    assert pal([0,1],[1,-1])==(1,1)
    assert pal([0,0,0],[1,1,1])==(F(9,4),F(3,2))
    for old,err in ((7,2),(9,0)):
        # Original positions 0,old -> 4,old-4 via disjoint swaps in a permutation.
        perm=list(range(old+1))
        for i,j in ((0,4),(old,old-4)):
            perm[i],perm[j]=perm[j],perm[i]
        a,b=perm[0],perm[old]
        assert abs((abs(a-b)-old)-(-4-4))==err
    assert all(len(set(t))==2 for t in zip((1,0),(0,2)))
    assert any(len(set(t))<2 for t in zip((1,0),(2,0)))
    print("moment endpoints",pair(1),pair(10),"palette equality and repetition verified")

def palette_test(rows,w,good):
    k,n=len(rows),len(rows[0])
    bins=strip(n,w)
    C=[B[0]+B[-1] for B in bins]
    old=pos(rows)
    raw=score(rows)
    count=0
    scores=Counter()
    def charge(x,y,D):
        return sum((1 if p[x]>=p[y] else -1)*z[x] for p,z in zip(old,D,strict=True))
    def bill(D):
        return sum(abs(charge(x,y,D)) for x,y in product(range(n),repeat=2))
    for u,A in good:
        T=[physical(n,w,j) for j in u]
        Y=[[C[T[i][old[i][x]]] for x in range(n)] for i in range(k)]
        shift=[[Y[i][x]-2*old[i][x] for x in range(n)] for i in range(k)]
        first=bill(shift)
        sq=Counter()
        size=0
        for parts in product(*(permutations(B) for B in bins)):
            order=sum(parts,())
            B=tuple(tuple(r[j] for j in order) for r in A)
            q=pos(B)
            assert check_rows(B)
            for i,x in product(range(k),range(n)):
                assert q[i][x] in bins[T[i][old[i][x]]]
                assert abs(q[i][x]-old[i][x])<=4*w
            delta=[[2*q[i][x]-Y[i][x] for x in range(n)] for i in range(k)]
            cost=score(B)
            assert 2*cost<=2*raw+6*136*k*n*w*w+3*(first+bill(delta))
            for x,y in product(range(n),repeat=2):
                sq[x,y]+=charge(x,y,delta)**2
            scores[cost]+=1
            count+=1
            size+=1
        assert size==48 and max(sq.values())<=size*8*k*w*w
    assert count==len(good)*48
    summary=(count,min(scores),max(scores),sum(x*t for x,t in scores.items()))
    assert summary=={3:(3072,270,342,954828),4:(4656,274,492,1955256)}[k]
    print("palette permutations applied, tripled scores min / max / sum",*summary)

def run():
    print("source",sha256(Path(__file__).read_bytes()).hexdigest())
    boundary()
    moment_and_variance()
    for c in ((1,3,0,0),(1,3,2,0),(4,5,2,5),(6,3,1,7)):
        conditional(*c)
    count=sum(geometry(n,w) for w in range(1,7) for n in range(4*w,6*w+1))
    assert count==406
    print("geometric thresholds",count)
    A=tuple(range(9))
    first=(A,(0,2,4,6,8,1,3,5,7),(1,3,5,7,0,2,4,6,8))
    ok=pilot(first,2)
    assert len(ok)==64
    palette_test(first,2,ok)
    assert not pilot((A,A,A),2)
    shifted=pos(tuple(tuple((x+i+1)%9 for x in A) for i in range(4)))
    good=pilot(shifted,2)
    assert len(good)==97 and sum(len(set(u))==1 for u,t in good)==4
    palette_test(shifted,2,good)
    assert try_color(shifted,2,(0,1,1,0)) is None
    print("PASS literal broad controls")

if __name__=='__main__':
    run()
