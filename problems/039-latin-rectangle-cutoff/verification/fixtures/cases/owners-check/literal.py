"""Finite controls on actual entries and signed class labels. No limiting claims."""
from fractions import Fraction as Q
from math import gcd,ceil,floor
from itertools import combinations

def check(v,label):
    if not v:raise ValueError(label)

def latin(A):
    n=len(A[0])
    return all(sorted(r)==list(range(n)) for r in A) and all(len(set(col))==len(A) for col in zip(*A))

def from_rows(A):
    check(latin(A),'not Latin')
    k,n=len(A),len(A[0])
    # Sum the physical column gaps into an unordered dictionary indexed by the symbols.
    weights={s:0 for s in combinations(range(n),2)}
    for row in A:
        for i,j in combinations(range(n),2):weights[tuple(sorted((row[i],row[j])))]+=j-i
    return Q(sum(abs(3*w-k*(n+1)) for w in weights.values()),3)

def score(P):
    n=len(P[0])
    center=Q(len(P)*(n+1),3)
    return sum(abs(sum(abs(row[x]-row[y]) for row in P)-center) for x,y in combinations(range(n),2))

def positions(A):
    return [tuple(r.index(x) for x in range(len(r))) for r in A]

def field(m,p,extra):
    labels={(i,j) for i in range(m) for j in range(m)}
    prim={(i,j) for i,j in labels if gcd(i,j,m)==1}
    check(extra<=labels and {(-i%m,-j%m) for i,j in extra}==extra,'negation stability')
    T=set(range(1,(p+1)//2))
    check(T.isdisjoint({p-x for x in T}) and T|{p-x for x in T}==set(range(1,p)),'transversal')
    rows={(z,t) for z in prim for t in T}
    symbols={(z,t,0) for z in labels for t in T}|{(z,t,1) for z in extra for t in T}
    return len(rows),len(symbols)

def run():
    check(from_rows([(0,1,2,3),(1,0,3,2)])==Q(16,3),'036 control')
    A=[(0,2,4,1,3),(1,3,0,4,2)]
    P=positions(A)
    exact=from_rows(A)
    check(exact==score(P),'physical positions')
    forward=score(A)
    check((exact,forward,2*exact)==(12,10,24),'forward and doubled controls')
    check(not latin([A[0],A[0]]),'bad column')
    # Use the classical Archimedean bounds 223/71 < pi < 22/7.
    lo,hi=6/Q(22,7)**2,6/Q(223,71)**2
    pair={(1,0),(5,0)}
    extra3=pair|{(0,0)}
    extra4=pair|{(0,1),(0,5)}
    widths=[field(6,5,s) for s in (set(),extra3,extra4)]
    check(widths==[(48,72),(48,78),(48,80)],'m=6')
    check(Q(48,80)<lo<hi<Q(48,78)<Q(48,72)==Q(2,3),'side of cutoff')
    check(floor(24/hi)==floor(24/lo)==39 and ceil(24/hi)==ceil(24/lo)==40,'floor/ceiling')
    k,n=field(6,13,extra4)
    check((k,n)==(144,240) and k<floor(n*lo)==floor(n*hi)==145,'moving does not force floor')
    check(ceil(24/Q(1,2))==48 and Q(24,48)==Q(1,2)>Q(24,49),'strict inequality')
    try:field(6,5,{(1,0)})
    except ValueError as err:check(str(err)=='negation stability','diagnostic')
    else:raise ValueError('asymmetric set accepted')
    # Integral distances and the center at m=3,D=0. Deliberately use
    # concrete cyclic rows. At p=7 only the fractional obstruction disappears.
    samples=[]
    for p in (5,7):
        k,n=field(3,p,set())
        A=[tuple((j+i)%n for j in range(n)) for i in range(k)]
        I=from_rows(A)
        check(I==score(positions(A)),'cyclic controls')
        center=Q(k*(n+1),3)
        gap=(n*(n-1)//2)*abs(center-round(center))
        check(I>=gap,'integral floor')
        if p==5:check((k,n,gap)==(16,18,51) and gap/n**3>Q(1,200),'wrong finite bound')
        if p==7:check((k,n,center,gap)==(24,27,224,0),'passing neighbor')
        samples.append([p,k,n,str(center),str(I),str(gap)])
    k,n=widths[0]
    A=[tuple((j+i)%n for j in range(n)) for i in range(k)]
    check(from_rows(A)==score(positions(A))==1178432,'48 by 72')
    print('PASS displayed 2x5 rows',exact,'forward',forward,'ordered',exact*2)
    print('PASS m=6',widths,'48x72 Latin score',from_rows(A),'strict versus requested floor 144 versus 145 at 240')
    print('PASS prime, rows, width, center, example score, fractional floor',samples)
    return samples

if __name__=='__main__':run()
