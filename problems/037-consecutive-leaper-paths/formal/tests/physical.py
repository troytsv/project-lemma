"""Check ordered board visits directly. Five older generators supply witnesses only.
Usage: python -I -B physical.py <directory containing the pinned generators>.
No solver, projection, production validator, or coordinate parser is imported.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import sys

data = Path(sys.argv[1]).resolve(strict=True)
pins = {
    'tiles': '3f0575def4a0913fed98d091b1c8166e40255370d0785cafa957176818148422',
    'attach': '36b72a67a1a54cd32b86853fe44e2a34848e5005110f8c89da44c6c96dbe9890',
    'rotate': '3f7f0a4928a02ddf0a0d0754023181a53484fa297c720512474f1636f88dec58',
    'extend': '24695544efa349abae4e16e5ca26799e33ef15416ce6ededb369516ff1836471',
    'theta': '1cf5110e571e1d22c54502232830bd94f449e29e432a4da614736d4f2d851d33',
}
if not __debug__ or not sys.dont_write_bytecode: raise SystemExit('Use -B and assertions')
for name, digest in pins.items():
    assert sha256((data / (name+'.py')).read_bytes()).hexdigest()==digest, name
sys.path.insert(0, str(data))
import tiles, attach, rotate, extend, theta
for name in pins:
    assert Path(sys.modules[name].__file__).resolve()==data/(name+'.py')

C = Counter()
def edge(u,v):
    return tuple(sorted((u,v)))

def edges(walk,closed):
    return list(zip(walk,walk[1:]+walk[:int(closed)]))

def literal(r,h,n,walk,closed):
    if closed and len(walk)<3: raise ValueError('short')
    if any(not(0<=i<h and 0<=j<n) for i,j in walk): raise ValueError('outside')
    if len(set(walk))!=len(walk): raise ValueError('repeat')
    for u,v in edges(walk,closed):
        if {abs(a-b) for a,b in zip(u,v)}!={r,r+1}: raise ValueError('move',u,v)
    C['literal']+=1

def read(r,n,P,c=False):
    literal(r,3*r+1,n,P,c)
    literal(r,n,3*r+1,[(x,y) for y,x in reversed(P)],c)

def reject(error,f):
    try:f()
    except ValueError as why:
        assert why.args[0]==error,why
        C['rejected '+error]+=1
        return why.args
    raise AssertionError('accepted '+error)

def middle(r,z):
    return r<=z[0]<=2*r

def marks(r,n):
    return {(y,x) for x in range(n) for y in range(r,2*r+1)}

def tone(r,z):
    return (z[0]-r+z[1])%2

def maximal(r,n,P,c=False,jump=None):
    read(r,n,P,c)
    assert len(P)==2*(r+1)*n-2*c
    assert marks(r,n)<=set(P)
    T=[i for i,(a,b) in enumerate(edges(P,c)) if middle(r,a) and middle(r,b)]
    assert len(T)==1+c
    if c:
        assert not jump
        if T[-1]==len(P)-1:C['closed wrap counted']+=1
    else:
        k=T[0]+1
        assert not middle(r,P[0]) and not middle(r,P[-1])
        assert all(middle(r,z)==(i%2==(i<k)) for i,z in enumerate(P))
        a=tone(r,P[k-1])
        assert k==2*(((r+1)*n+1-a)//2)
        assert len(P)-k==2*(((r+1)*n+a)//2)
        if jump: assert tuple(P[k-1:k+1])==jump
        if k!=len(P)-k: C['unequal halves']+=1
    C['maximal cycle' if c else 'maximal path']+=1

def ports(r,P,c,a,side=0):
    valid={}
    for u,v in edges(P,c):
        for x,y in [(u,v),(v,u)]:
            if x[1]==side and y[1]==(side-r if side else r) and middle(r,x) and not middle(r,y) and tone(r,x)==a:
                k=y[0] if y[0]<r else y[0]-(2*r+1)
                assert 0<=k<r and x[0]-r in (k,k+1)
                valid[k]=(x,y)
    return valid

def graph(triples):
    D=defaultdict(set)
    for u,z,v in triples:
        for x in u,v:
            assert x!=z and x not in D[z]
            D[x].add(z)
            D[z].add(x)
    assert all(len(d)==2 for d in D.values())
    return D

def tour(D):
    P=[min(D)]
    while True:
        nxt=min(D[P[-1]]-set(P[-2:-1]))
        if nxt==P[0]:break
        assert len(P)<len(D)
        P.append(nxt)
    if len(P)!=len(D): raise ValueError('disconnected')
    return P

def colour(r,n,P,a):
    read(r,n,P,True)
    M={x for x in marks(r,n) if tone(r,x)==a}
    assert {z for z in P if middle(r,z)}==M
    assert all(tone(r,z)==(a if z in M else 1-a) for z in P)
    assert len(P)==2*len(M)
    assert ports(r,P,True,a)
    C['one-family cycle']+=1

def panel(r,a,k):
    w=4*r+2
    P=tour(graph(attach.tab(r,a,k)))
    colour(r,w,P,a)
    assert k in ports(r,P,True,a) and k in ports(r,P,True,a,w-1)
    return P

# Replace the specified edge by the cut ordered panel, checking the old
# order directly rather than inferring it from the edge set.
def move(Z,t):
    return (Z[0],Z[1]+t)

def add(r,n,P,c,contacts):
    w=4*r+2
    routes={}
    for a,(u,v) in enumerate(contacts):
        k,=[k for k,e in ports(r,P,c,a).items() if e==(u,v)]
        Q=panel(r,a,k)
        y,z=ports(r,Q,True,a,w-1)[k]
        j=Q.index(z)
        Q=Q[j:]+Q[:j]
        if Q[-1]!=y: Q=[Q[0]]+list(reversed(Q[1:]))
        assert Q[-1]==y
        routes[u,v]=Q
        routes[v,u]=Q[::-1]
    T=[]
    for i,u in enumerate(P):
        T.append(move(u,w))
        if i+1<len(P) or c:
            T.extend(routes.get((u,P[(i+1)%len(P)]),()))
    read(r,n+w,T,c)
    assert len(T)-len(P)==2*(r+1)*w
    assert [x for x in T if x[1]>=w]==[move(u,w) for u in P]
    assert marks(r,w)<=set(T)
    assert T[0]==move(P[0],w)
    if not c: assert T[-1]==move(P[-1],w)
    bonds={edge(x,y) for x,y in edges(T,c)}
    for x,y in edges(P,c):
        assert (edge(move(x,w),move(y,w)) in bonds)==((x,y) not in routes)
    for x,y in contacts: assert edge(x,y) in bonds
    C['two-contact inserts']+=1
    return T

def sparse():
    P=[(3,0),(6,4),(3,8),(6,12),(2,9),(6,6),(2,3),
       (6,0),(3,4),(7,1),(4,5),(7,9),(3,6),(7,3)]
    read(3,13,P,True)
    a,b=((3,0),(7,3)),((6,0),(2,3))
    assert not ports(3,P,False,0)
    assert ports(3,P,True,0)[0]==a and ports(3,P,True,1)[2]==b
    assert b[::-1] in edges(P,True)
    reject('repeat',lambda:read(3,13,P+P[:1]))
    reject('outside',lambda:read(3,12,P,True))
    reject('short',lambda:read(3,13,P[:2],True))
    reject('move',lambda:read(3,13,P[:-1],True))
    read(3,13,P[:-1],False)
    for c in (True,False):
        S=P if c else P[6:]+P[:1]
        for Q in (S,S[::-1]):
            read(3,13,Q,c)
            T=add(3,13,Q,c,[a,b])
            U=add(3,27,T,c,[a,b])
            assert len(U)==(238 if c else 233)
            assert U[0]==move(Q[0],28)
            if not c: assert U[-1]==move(Q[-1],28)
        print('sparse',c,len(S),'to',len(U),'forward endpoints',move(S[0],28),move(S[-1],28) if not c else 'closed')

def jumps(r,n,P,u,v):
    if P.index(u)>P.index(v): P=P[::-1]
    maximal(r,n,P,False,(u,v))
    maximal(r,n,P[::-1],False,(v,u))
    C['oriented jumps']+=2

def check_cycle(r,n,P):
    maximal(r,n,P,True)
    i=next(i for i,(x,y) in enumerate(edges(P,True)) if middle(r,x) and middle(r,y))
    j=i+1
    maximal(r,n,P[j:]+P[:j],True)  # put a middle jump at wrap

def multiples():
    for r,q in [(3,1),(3,2),(4,1),(5,2),(8,1)]:
        w=4*r+2
        n=q*w
        check_cycle(r,n,tiles.tiles(r,q,True))
        for i in range(n-r-1):
            j=i+r+1
            for l,b in ((i,j),(j,i)):
                u,v=(r,l),(2*r,b)
                P=tiles.tiles(r,q,join=(u,v))
                jumps(r,n,P,u,v)
                if i<w<=j: C['seam jumps']+=2
        print('multiple',r,n,'oriented',4*(n-r-1))
    bad=tiles.tiles(3,1,bad_mirror=True)
    assert len(bad)==len(set(bad))==112
    e=reject('move',lambda:read(3,14,bad))
    assert e==('move',(4,7),(1,9)),e
    # A degree check alone accepts a disjoint union of complete family cycles.
    M=attach.tab(3,0,1)+attach.tab(3,1,1)
    D=graph(M)
    assert len(D)==112
    for u,v in D.items():
        for y in v:literal(3,10,14,[u,y],False)
    reject('disconnected',lambda:tour(D))
    altered=tour(graph(attach.tab(4,1,2,True)))
    z=reject('move',lambda:read(4,18,altered,True))
    assert len(panel(4,1,2))==len(altered)==90
    print('wrong mirror',e,'changed auxiliary',z,'disconnected',len(D),'degree two')
    try:tiles.tiles(3,2,missing=(0,14))
    except AssertionError as why: assert why.args==('disconnected',)
    else:raise AssertionError('missing seam')
    C['rejected missing seam']+=1

def samples():
    for r,n in [(3,15),(4,19),(4,20),(4,22),(4,35),(5,23),(6,27),(7,31)]:
        w=4*r+2
        assert w<n<2*w
        A,layers,_=attach.core(r,n)
        Z=[tour(graph(T)) for T in A]
        for a,U in enumerate(Z):
            colour(r,n,U,a)
            assert layers[a] in ports(r,U,True,a)
        assert set(Z[0]).isdisjoint(Z[1])
        assert sum(map(len,Z))==2*(r+1)*n
        R=attach.attach(r,n,True)
        check_cycle(r,n,R)
        chosen=[ports(r,R,True,a)[layers[a]] for a in (0,1)]
        V=add(r,n,R,True,chosen)
        check_cycle(r,n+w,V)
        # A jump on either side of the old left boundary, after growth.
        for i,j in ((w-1,w+r),(w+r,w-1)):
            P=attach.attach(r,n+w,jump=(i,j))
            jumps(r,n+w,P,(r,i),(2*r,j))
        print('seed',r,n,'sizes',list(map(len,Z)),'layers',layers,'closed',len(R),'to',len(V))
    P=attach.attach(4,19,jump=(9,4))
    assert (P[0],P[-1])==((3,8),(9,5)),(P[0],P[-1])
    assert P[95:97]==[(8,4),(4,9)],P[95:97]
    maximal(4,19,P,False,((8,4),(4,9)))
    maximal(4,19,P[::-1],False,((4,9),(8,4)))
    assert P[::-1][93:95]==[(4,9),(8,4)]
    print('r=4 n=19 directed split, first piece 96 forward, 94 reversed')

if __name__=='__main__':
    sparse()
    multiples()
    samples()
    print(dict(sorted(C.items())))
