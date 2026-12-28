"""Independent finite witnesses for the premises of changed_growth. No sampling."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt

def control():
    m,p,K=2,2213,3
    d=p-1
    assert all(p%a for a in range(2,isqrt(p)+1))
    e=Q(1,1+isqrt(d-1))
    assert e==Q(1,48)
    H=list(product(range(2),repeat=2))
    U=range(1,p)
    # G is the sum-zero projection of a tent and its reflection, for each of four classes.
    def tent(a,t):
        return max(0, 2-32*abs(min(t,1-t)-Q(2*a+1,16)))
    def G(i,t):
        y=[tent(j,t) for j in range(4)]
        return y[i]-sum(y)/4 if any(y) else Q(0)
    X=[Q(k,16) for k in range(17)]
    Y=[[G(i,t) for t in X] for i in range(4)]
    amplitude=max(abs(y) for row in Y for y in row)
    lip=max(16*abs(y-x) for row in Y for x,y in zip(row,row[1:]))
    assert amplitude==Q(3,2)<=K*m
    assert lip==24==K*m**3 and (K*m**3)**2<=d
    assert (K-1)*m**3<lip and ((K+3)*m**3)**2>d
    grid=[[t+e*y for t,y in zip(X,row)] for row in Y]
    def inv(i,t):
        matches=[X[j]+(t-x)/(16*(y-x)) for j,(x,y) in enumerate(zip(grid[i],grid[i][1:])) if x<=t<=y]
        assert len(set(matches))==1
        return matches[0]
    def values(i,h):
        arg=Q(h,2)
        out=[]
        for s in U:
            t=(Q(s,p)+arg)%1
            u=2*min(t,1-t)
            y=inv(i,u)
            assert y+e*G(i,y)==u
            out.append((y,u-e*G(i,u)))
        return out
    table=[[values(i,h) for h in range(2)] for i in range(4)]
    totals=[]
    for b in H[1:]:
        data=[table[i][sum(x*y for x,y in zip(b,a))%2] for i,a in enumerate(H)]
        counts=Counter(y for row in data for y,_ in row)
        # The physical transversal 1,2,...,d/2, distinct from the odd representatives of field_controls.
        half=Counter(y for row in data for y,_ in row[:d//2])
        assert counts==half+half
        ranks={}
        start=0
        for y,count in sorted(half.items()):
            ranks[y]=Q(2*start+count,4*d)
            start+=count
        assert start==2*d
        errors=[d*abs(ranks[y]-v) for row in data for y,v in row]
        assert 0<max(errors)<=K**2*m**4
        totals.append((len(errors),max(errors)))
    print("growth input m p K",m,p,K,"amplitude",amplitude,"Lip",lip,"checked",sum(c for c,_ in totals))
    print("d*abs error by b",",".join(str(x) for _,x in totals),"cap",K**2*m**4)
    print("REJECT K=2 slope, K=6 scale condition and exact leading profile without rank error")

def law():
    # Ordinary nonzero means at p=7. Every fixed mixture on regular lines
    # enjoys the convexity inequality. Pointwise selection loses this check.
    s=range(1,7)
    R=range(2,6)
    def err(i,r):
        def D(x,y): return int(y==i*x%7)
        return Q(sum(D(x,r*x%7) for x in s),6)-Q(sum(D(x,y) for x in s for y in s),36)
    fixed=max(sum(abs(err(i,r)) for r in R) for i in R)
    shared=sum(abs(sum(err(i,r) for i in R)/4) for r in R)
    varying=sum(abs(err(r,r)) for r in R)
    assert shared==Q(1,3)<fixed==Q(4,3)<varying==Q(10,3)
    print("common uniform, maximum fixed, slope-selected",shared,fixed,varying)

if __name__=="__main__":
    assert __debug__
    control()
    law()
