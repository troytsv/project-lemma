"""Transcribe the final layer diagrams as literal visits. No matching or search.
The cap, straight rows and hub follow Cap, Straight, Short, Long. At 4r+3
use odd.py. Repeated widths take one checked tile per family. All boards
are read in their physical coordinates by the separate checker.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from physical import (read,colour,graph,tour,ports,add,panel,check_cycle,
                      maximal,middle,tone,reject)
from odd import marks as extra

def ends(r,l,t,p):
    if p:
        for T in ends(r,t,l,0):
            yield tuple(4*r+3-x for x in T)
        return
    yield 2*r+1,r,0
    for i in range(r+1):
        x=2*i
        if i:
            spare=x-2*r-2
            if spare>=-l:
                yield x-1,x-r-2,spare
                yield spare,x-r-1,x
            else:yield x-1,(x+r if x<=r else x-r-1),x
        y=x+2*r+2
        yield x,x+r+1,y
        if x<t:
            yield y,y+r+1,y+2*r+2
            yield y+2*r+2,y+r+2,y+1
        else:yield y,(y+r+1 if x+2<=r else y-r),y+1

def straight(r,l,t,p):
    for j in range(2*r+2):
        x=2*j
        first,last=x+p,x+1-p
        left,right=x-2*r-p,x+2*r+2-p
        if -l<=left<0:
            yield first,x-r,left
            yield left,x-r+1-2*p,last
        elif 4*r+4<=right<4*r+4+t:
            yield first,x+r+1,right
            yield right,x+r+2-2*p,last
        else:yield first,(x+r+1 if x<r else x-r),last

def hub(r,l,t,wrong=False):
    q,p=l//2,t//2
    a=r-q
    if l:
        yield 2*a,r-l,-l
        for x in range(-l,-1):yield x,x+r+1,x+1
        yield -1,r,2*r+1
    if t:
        assert a<=p<=r and t==2*p
        yield 2*p+2*r+3,3*r+3+t,4*r+3+t
        for x in range(4*r+5,4*r+4+t):yield x,x-r-1,x-1
        yield 4*r+4,3*r+3,2*r+2
        yield 0,r+1,1
        if p<r:yield 4*r+2,3*r+2,4*r+3
        for i in range(1,a):yield 2*i,2*i-r,2*i+1
        for i in range(p+1,r):yield 2*i+2*r+2,2*i+3*r+3,2*i+2*r+3
        for i in range(p,r):yield 2*i+1,2*i+r+2,2*i+2
        for i in range(a):yield 2*i+2*r+3,2*i+r+3,2*i+2*r+4
        for i in range(a,p):
            yield 2*i+1,2*i+r+2,2*i+2*r+3
            yield 2*i+2,2*i+r+3,2*i+2*r+4
        return
    if not l:
        yield 0,r,2*r
        yield 1,r+1,2*r+1
        yield 2*r+2,3*r+3,2*r+3
    elif (q%3!=2)^wrong:
        yield 0,r+1,2*r+2
        yield 1,r+2,2*r+3
    else:
        yield 0,r+1,1
        yield 2*r+2,3*r+3,2*r+3
    yield 4*r+2,3*r+2,4*r+3
    for i in range(1,a):
        yield 2*i,2*i+r+1,2*i+2*r+2
        yield 2*i+1,2*i+r+2,2*i+2*r+3
    for i in range(a,r):
        yield 2*i+1,2*i+r+1,2*i+2*r+2
        yield 2*i+2,2*i+r+2,2*i+2*r+3

def layers(r,a,l,t,wrong=False):
    w=4*r+4+l+t
    for k in range(r):
        if k==1:
            R=hub(r,l,t,wrong)
        elif k in (0,r-1):
            R=ends(r,l,t,(a+l+(r if k else 0))%2)
        else:
            R=straight(r,l,t,(a+l+k+1)%2)
        def mark(x):return r+k+(a+k+x+l)%2,x+l
        def aux(y):return k+(2*r+1)*((k+y+l+r+a+1)%2),y+l
        occupied=set()
        for x,y,z in R:
            assert 0<=y+l<w and y not in occupied
            occupied.add(y)
            yield mark(x),aux(y),mark(z)

def initial(r,n):
    E=n-4*r-4
    assert -1<=E<4*r
    if E<0:
        data=[extra(r,a) for a in (0,1)]
        s=2
    else:
        t=2*(E//2-E//4) if E>=2*r else 0
        l=E-t
        data=[list(layers(r,a,l,t)) for a in (0,1)]
        s=l+l%2
    G=[graph(A) for A in data]
    Z=[tour(D) for D in G]
    parts=[]
    for a,P in enumerate(Z):
        colour(r,n,P,a)
        assert 1 in ports(r,P,True,a)
        x=s+a*(r+1)
        first,last=(r+a*r,x),(r+a*r,x+2*r+2)
        # Select the actual bar, not an arbitrary neighbouring vertex.
        u,=[u for u in G[a][first] & G[a][last] if u[1]==x+r+1]
        h=P.index(u)
        Q=P[h+1:]+P[:h]
        if Q[0]!=first: Q.reverse()
        assert (Q[0],Q[-1])==(first,last)
        parts.append(Q)
    assert set(Z[0]).isdisjoint(Z[1])
    R=parts[0]+parts[1][::-1]
    check_cycle(r,n,R)
    assert all(1 in ports(r,R,True,a) for a in [0,1])
    if (r,n)==(3,15):
        U=parts[0]+parts[1]
        read(r,n,U,False)
        assert len(set(U))==118
        assert all(1 in ports(r,U,False,a) for a in [0,1])
        assert reject('move',lambda:read(3,15,U,True))==('move',(6,14),(3,2))
        print('118 visits with both contacts but wrong wrap (6,14)->(3,2) rejected')
    return Z,R

def at(P,x):
    k=P.index(x)
    return P[k:]+P[:k]

def row(P,x,y):
    Q=at(P,x)
    if Q[-1]!=y:Q=[Q[0]]+Q[:0:-1]
    assert Q[-1]==y
    return Q

def grow(r,n,Z,R):
    w=4*r+2
    L=[ports(r,P,True,a)[1] for a,P in enumerate(Z)]
    result=[]
    for a,P in enumerate(Z):
        D=panel(r,a,1)
        x,y=ports(r,D,True,a,w-1)[1]
        V=[(i,j+w) for i,j in row(P,*L[a])]
        Q=V+row(D,x,y)
        colour(r,n+w,Q,a)
        assert 1 in ports(r,Q,True,a)
        result.append(Q)
    closed=add(r,n,R,True,L)
    check_cycle(r,n+w,closed)
    return result,closed

def path(r,n,Z,u,v):
    a=tone(r,u)
    assert tone(r,v)==1-a
    return at(Z[a],u)[::-1]+at(Z[1-a],v)

def length(r,n,L,u):
    k=next(i+1 for i in range(len(L)-1) if middle(r,L[i]) and middle(r,L[i+1]))
    half=(r+1)*n
    assert k-half==(half%2)*(1-2*tone(r,u))
    return k

def probes(r,n,Z,alljumps):
    w=4*r+2
    m=n-r-1
    cols=range(m) if alljumps else sorted({0,1,m-1,*[k*w-1 for k in range(1,n//w)]})
    total=0
    for c in cols:
        assert 0<=c<m
        for i,j in ((c,c+r+1),(c+r+1,c)):
            for u,v in [((r,i),(2*r,j)),((2*r,j),(r,i))]:
                T=path(r,n,Z,u,v)
                maximal(r,n,T,False,(u,v))
                k=length(r,n,T,u)
                assert T[k-1:k+1]==[u,v]
                total+=1
    return total

def test():
    # Boundary between regimes, all phases of the short change, overlap
    # empty or at either end. r=3 has no straight layer, r=4 has one.
    seeds={3: [-1,0,1,2,3,4,5,6,7,8,9,10,11],
           4: [-1,0,1,4,6,7,8,9,14,15], 5:[-1,3,9,10,11,19],
           6:[-1,7,10,11,12,23], 10:[17,18,19,20,21,34,39],13:[-1,25,26,51]}
    count=added=0
    for r,Q in seeds.items():
        for e in Q:
            n=4*r+4+e
            Z,R=initial(r,n)
            count+=probes(r,n,Z,(r,n) in [(3,15),(4,19),(4,27),(4,35)])
            if (r,e) in [(3,-1),(3,0),(4,-1),(4,7),(4,8),(4,15),(5,11),(6,12)]:
                for q in [1,2]:
                    Z,R=grow(r,n,Z,R)
                    n+=4*r+2
                    added+=1
                    count+=probes(r,n,Z,False)
            print('checked',r,4*r+4+e,'through',n)
    for r,l in [(3,1),(3,4),(4,6),(6,11),(13,25)]:
        P=list(layers(r,1,l,0,True))
        # Erroneous local choice passes degree two and move checks.
        G=graph(P)
        for v,T in G.items():
            for z in T: read(r,4*r+4+l,[v,z])
        reject('disconnected',lambda:tour(G))
    print('PASS',sum(map(len,seeds.values())),'new seeds',added,'extensions',count,
          'oriented prescribed jumps, five wrong connections rejected')
if __name__=='__main__':test()
