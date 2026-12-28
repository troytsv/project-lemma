"""Finite literal controls for the rounding, norm, energy and alias interfaces.
No claim that the tiny arrays come from a large-prime stage."""
from fractions import Fraction as Q
from itertools import combinations,permutations,product
from math import floor,ceil,gcd
if not __debug__:raise RuntimeError('assertions required')

def latin(B):
    return all(sorted(r)==list(range(len(B[0]))) for r in B) and all(
           len(set(col))==len(B) for col in zip(*B))
def inv(B):
    return tuple(tuple(r.index(x) for x in range(len(r))) for r in B)
def imbalance(P):
    k,n=len(P),len(P[0])
    return sum(abs(sum(abs(r[x]-r[y]) for r in P)-Q(k*(n+1),3))
               for x,y in combinations(range(n),2))
def split(B):
    # Count separating column cuts directly on displayed entries.
    k,n=len(B),len(B[0])
    return Q(sum(abs(3*sum((x in r[:j])!=(y in r[:j]) for j in range(1,n) for r in B)
                     -k*(n+1)) for x,y in combinations(range(n),2)),3)

minima={}
for n,text in [(4,['0213','2130','1302']),(5,['01423','14230','42301'])]:
    B=tuple(tuple(map(int,r)) for r in text)
    P=inv(B)
    assert latin(B) and latin(P) and P!=B and inv(P)==B
    true,wrong=imbalance(P)/n**3,imbalance(B)/n**3
    assert true==split(B)/n**3=={4:Q(1,16),5:Q(12,125)}[n]
    assert wrong==Q(8,n**3)
    assert (true<Q(2,25))==(n==4) and (wrong<Q(2,25))==(n==5)
    print('literal',n,'score',true,'misreading entries as positions',wrong)
    if n==5:
        short=tuple(tuple(x-1 for x in r if x) for r in B)
        assert not latin(short) and all(sorted(r)==list(range(4)) for r in short)
    # All first-row-normalized boards. Relabeling by the first row is score preserving.
    row=tuple(range(n)); perms=list(permutations(row))
    count=0; best=None; witness=None
    for u,v in product(perms,repeat=2):
        L=(row,u,v)
        if not latin(L):continue
        count+=1
        raw=split(L)
        assert raw==imbalance(inv(L))
        if best is None or raw<best:best,witness=raw,L
    assert (count,best)=={4:(24,4),5:(552,6)}[n] and best<=split(B)
    minima[n]=best/n**3
    print('minimum',n,'boards',count,'A',best,'normalized',best/n**3,'witness',witness)
    # Signed unordered energy vs an ordered count from the first and last of the triple.
    E=clipped=ordered=0; deviation=Q(0)
    for x,y in combinations(range(n),2):
        for z in range(n):
            if z in (x,y):continue
            h=sum((r.index(x)-r.index(z))*(r.index(y)-r.index(z))<0 for r in B)
            d=3*h-len(B)
            E+=d*d
            clipped+=max(0,d)**2
    for x,y,z in permutations(range(n),3):
        h=sum(next(t for t in r if t in (x,y,z))!=z and
              next(t for t in reversed(r) if t in (x,y,z))!=z for r in B)
        ordered+=(3*h-len(B))**2
        deviation+=(Q(h,len(B))-Q(1,3))**2
    H2=deviation/(n*(n-1)*(n-2))
    assert E==9*len(B)**2*(n*(n-1)//2)*(n-2)*H2 and ordered==2*E and clipped<E
    assert (E,ordered,clipped,H2)=={4:(36,72,18,Q(1,27)),5:(162,324,90,Q(1,15))}[n]
    print('signed',n,'E',E,'ordered',ordered,'clipped',clipped,'H^2',H2)

# Bracket 3 < pi < 22/7 only for interpreting the tiny endpoint probe.
lo,hi=6/Q(22,7)**2,Q(2,3)
assert 4<3/hi and 3/lo<5 and 2<4*lo and 4*hi<3<5*lo and 5*hi<4
def dims(a,k):
    t,s=floor(k/a),ceil(k/a)
    assert k<=t<=s<=t+1 and floor(a*s)==k==ceil(a*t)
    return k,t,s
for a in (lo,hi,Q(7,10),Q(3,4)):
    k,t,s=dims(a,3)
    assert (s,t)==((4,4) if a==Q(3,4) else (5,4))
    if s!=t:assert floor(a*t)==2 and ceil(a*s)==4
assert dims(Q(9,10),2)==(2,2,3) # a small square on the ceiling side
assert dims(hi,4)[2]==6 and dims(hi,2)[2]==3 # 4>0,2>1 do not force growth
for a in (lo,Q(3,5),hi,Q(3,4),Q(99,100)):
    A=floor(a/(1-a))+1
    for _ in range(7):
        k,t,s=dims(a,A+1)
        assert A<k<t
        A=s
print('PASS critical bracket, coinciding widths, small-square exception and strict successor threshold')
classes=((0,0),(0,1),(1,0),(1,1),(0,0))
b=sum(gcd(x,y,2)==1 for x,y in product(range(2),repeat=2))
assert b==3 and ceil(b/lo)==ceil(b/hi)==5
def charge(z):
    return Q(b*sum(z[x]==z[y] for x,y in permutations(range(len(z)),2)),3*len(z)**2)
assert charge(classes)==Q(2,25) and charge(classes[:-1])==0
assert charge(classes[:3]+classes[4:])==Q(1,8) # thin, but not the required Pack price
price=lambda C,d:Q(2*b*max(d,0),3*C**2)
assert charge(classes)==price(5,5-2**2)>price(5,2**2-5)==0
assert charge(classes[:-1])==price(4,4-2**2)==price(4,2**2-4)
print('PASS alias 2/25, reduced 0, wrong thin price 1/8')

# In the strict region the widths on the two sides can coincide. Here even
# the true minima coincide, so one K tests changing either side of the conjunction.
assert hi<Q(3,4)
k,t,s=dims(Q(3,4),3)
f=minima[4]
assert (k,t,s)==(3,4,4) and f==Q(1,16)
K=(s*f**256+s*f**255)/2
test=lambda u,v: s*f**u<=K and t*f**v<=K
assert 0<s*f**256<K<t*f**255
assert test(256,256) and not test(256,255) and not test(255,256)
assert s*f**256<=s*f**256 and not s*f**256<s*f**256
print('PASS same K, exact 3 by 4 minima on both sides, 256 holds and either change to 255 fails')
