"""Literal membership, key multiplicity, midpoint and distinctness controls.
No imported phase code. All arithmetic is exact; no Lean reflection."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product,permutations
from math import gcd

def raw(m,p,a,b,x,j):
    u = Q(sum(i*k for i,k in zip(a,b)),m) + Q(x*j,p)
    # Twice the distance to the nearest integer, using Python's ties-to-even.
    return 2*abs(u-round(u))

def all_rows(m):
    return [b for b in product(range(m),repeat=2) if gcd(m,*b)==1]

def example(m,p,T,a,c,x,y):
    L=all_rows(m)
    d=p-1
    basic=Q(sum(abs(raw(m,p,a,b,x,j)-raw(m,p,c,b,y,j))
                for b in L for j in T),len(L)*len(T))
    other=Q(sum(abs(raw(m,p,a,b,s,1)-raw(m,p,c,b,t,1))
                for b in L for s,t in product(range(1,p),repeat=2)),len(L)*d*d)
    return basic,other,basic-other

def errors():
    a,c=(5,0),(0,0)
    assert len(all_rows(25))==600
    assert Counter(b[0]%5 for b in all_rows(25))=={0:100,1:125,2:125,3:125,4:125}
    e=example(25,5,[1,2],a,c,1,2)
    f=example(25,5,[1,2],a,c,1,1)
    assert e==(Q(11,40),Q(17,60),-Q(1,120))
    assert f==(Q(7,24),Q(17,60),Q(1,120))
    assert e[2]!=0 and f[2]!=0
    print("noncoprime all 600 primitive rows",e,f)
    h=example(4,5,[1,2],(2,0),(2,0),1,2)
    assert h==(Q(2,5),Q(1,5),Q(1,5))
    print("half turn",h)

def classes(m,E,p,T,duplicates):
    neg=lambda u:(u[0],(-u[1])%m,(-u[2])%m)
    assert set(map(neg,E))==set(E) and len(E)==len(set(E))
    assert set(T).isdisjoint({p-x for x in T}) and len(T)==(p-1)//2
    B=len(all_rows(m)); C=len(E); D=duplicates
    k,n,d=B*len(T),C*len(T),p-1
    weights=Counter()
    collisions=0
    for a,c in product(E,repeat=2):
        signs=(a[1:]==c[1:])+(a[1:]==neg(c)[1:])
        coords=(a==c)+(a==neg(c))
        pi=Q(coords,2)-Q(1,C)
        actual=Q(1,3)+Q(signs,3*d)-2*pi/(3*d)
        diff=actual-Q(n+1,3*n)
        assert diff==Q(signs-coords,3*d)
        weights[signs-coords]+=1
        collisions+=(a!=c and a[1:]==c[1:])
        if a[0]==c[0]:
            assert diff==0
    F=sum(1 for a in E if a[0] and a==neg(a))
    assert set(weights)<={0,1,2}
    assert weights[2]==2*F and weights[1]==4*(D-F)
    assert collisions==2*D
    assert weights[1]+2*weights[2]==4*D
    regular=Q(len(T)**2*(weights[1]+2*weights[2]),3*d)
    same=len(T)*collisions
    crude=Q(k,2*n*n)*(regular+same)
    close=Q(k,2*n*n)*(regular+Q(same,3))
    assert crude==Q(4*B*D,3*C*C) and close==Q(2*B*D,3*C*C)
    print(f"{m=} {C=} {D=} {F=} {n=} {k=}",sorted(weights.items()),collisions,crude,close)
    return weights

def midpoints(keys,weight=Q(1,2)):
    out={}
    for i,t in keys.items():
        k=sum(u<t for u in keys.values())
        r=sum(u==t for u in keys.values())
        out[i]=Q(k+weight*r,len(keys))
        if weight==Q(1,2):
            assert out[i]==sum(Q(2*j+1,2*len(keys)) for j in range(k,k+r))/r
    return out

def ties():
    # Phase zero has an original and a second copy, each with both labels.
    m,p,T=2,5,[1,2]
    E=[(0,*a) for a in product(range(m),repeat=2)]+[(1,0,0)]
    weights=classes(m,E,p,T,1)
    assert weights==Counter({0:23,2:2})
    def key(a,x,b,j,h):
        u=raw(m,p,a[1:],b,x,j)
        if h and a[1:]==(0,0):
            return {Q(2,5):Q(1,5),Q(4,5):Q(4,5)}[u]
        return u
    L=all_rows(m)
    P,Q0=((0,0,0),1),((1,0,0),1)
    w=(Q(1,3),Q(2,3))
    shared=independent=0
    actual=Counter()
    for b,j in product(L,T):
        M=[]
        for h in range(2):
            keys={(a,x):key(a,x,b,j,h) for a,x in product(E,T)}
            pool={(a,x):key(a,x,b,1,h) for a,x in product(E,range(1,p))}
            full=Counter(pool.values()); obs=Counter(keys.values())
            assert obs+obs==full
            mid=midpoints(keys)
            fullmid=midpoints(pool)
            assert all(mid[a,x]==fullmid[a,(x*j)%p] for a,x in keys)
            M.append(mid)
            if h==0:
                vals=sorted(obs)
                assert [obs[t] for t in vals]==[2,3,2,3]
                i,k=(next(v for v in keys if keys[v]==t) for t in vals[1:3])
                assert [midpoints(keys,u)[k]-midpoints(keys,u)[i]
                        for u in [Q(1,2),0,1]]==[Q(1,4),Q(3,10),Q(1,5)]
                assert mid[P]==mid[Q0]
                group=[i for i,t in keys.items() if t==keys[P]]
                orders=list(permutations(group))
                tie=Q(sum(abs(vec.index(P)-vec.index(Q0)) for vec in orders),
                      len(orders)*len(keys))
                assert tie==Q(2,15)
        a0,a1=M[0][P],M[1][P]
        actual[j,a0,a1]+=1
        if j==1: assert (a0,a1)==(Q(7,20),Q(1,5))
        if j==2: assert a0==a1
        shared+=sum(w[i]*abs(M[i][P]-M[i][Q0]) for i in range(2))
        independent+=sum(w[i]*w[k]*abs(M[i][P]-M[k][Q0]) for i,k in product(range(2),repeat=2))
    shared/=len(L)*len(T); independent/=len(L)*len(T)
    assert shared==0 and independent==Q(1,30)
    print("pooled midpoint ties and shared vs independent",sorted(actual.items()),shared,independent,"tie order",tie)

def sign():
    # A sign replacement made separately at one primitive row can fail.
    m,p,a,c=3,5,(1,0),(0,0)
    T=[1,2]
    L=all_rows(m)
    f=lambda b,j: abs(raw(m,p,a,b,1,j)-raw(m,p,c,b,2,j))
    one=next(b for b in L if f(b,1)!=f(b,-1))
    g=lambda b: ((1,2) if b!=one else (p-1,2))
    pos=sum(f(b,j) for b,j in product(L,T))
    full=sum(f(b,j) for b,j in product(L,range(1,p)))
    changed=sum(f(b,j) for b in L for j in g(b))
    assert 2*pos==full!=2*changed
    print("signed b-dependent failure",one,pos,Q(full,2),changed)

if __name__=="__main__":
    errors()
    ties()
    classes(3,[(0,*a) for a in product(range(3),repeat=2)]+[(1,1,0),(1,2,0)],5,[1,2],2)
    classes(6,[(0,x,y) for x,y in product(range(6),repeat=2) if x%2+y%2],7,[1,5,3],0)
    sign()
    print("PASS composite, signs, restriction, copies, literal ties and calibration controls")
