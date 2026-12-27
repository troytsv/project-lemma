"""Physical control for the integrated result. Run with -I -B and original/ as argument.
The conventional generators supply examples only. All decisions in this reader
use actual visits, never the auxiliary links as stand-ins for visits.
"""
from collections import Counter
from itertools import product, pairwise
from pathlib import Path
import re
import sys

if not __debug__ or not sys.dont_write_bytecode:raise SystemExit('Need -B and assertions')
root=Path(sys.argv[1]).resolve(strict=True)
formal=Path(__file__).resolve().parent.parent/'formal'
sys.path.insert(0,str(root))
import fold,narrow,plusone,plustwo,diamond
for mod in [fold,narrow,plusone,plustwo,diamond]:
    assert Path(mod.__file__).resolve()==root/(mod.__name__+'.py')

counts=Counter()

def offsets(r):
    return {(a*s,b*t) for a,b in ((r,r+1),(r+1,r)) for s,t in product([-1,1],repeat=2)}

def inspect(r,n,P,L,closed=False):
    h=3*r+1
    assert len(P)==len(set(P))==L and (L>=3 or not closed)
    steps=offsets(r)
    for height,width,Q in [(h,n,P),(n,h,[(x,y) for y,x in reversed(P)])]:
        assert all(0<=i<height and 0<=j<width for i,j in Q)
        assert all((i-a,j-b) in steps for (i,j),(a,b) in pairwise(Q+Q[:int(closed)]))
    counts['walks']+=1

def jumps(r,n,P,closed):
    b=2*(r+1)*n
    inspect(r,n,P,b-2*closed,closed)
    M=set(product(range(r,2*r+1),range(n)))
    assert M<=set(P)
    crossings=[(k,u,v) for k,(u,v) in enumerate(pairwise(P+P[:int(closed)]),1)
               if u in M and v in M]
    assert len(crossings)==1+closed
    if not closed:
        k,u,v=crossings[0]
        assert {u[0],v[0]}=={r,2*r} and abs(u[1]-v[1])==r+1
        assert k==((r+1)*n + (1 if (sum(u)-r)%2==0 else 0))//2*2
    return crossings

def test_junction():
    for r,n in ((3,13),(4,16),(4,17),(5,19),(5,20),(5,21),(6,22),(6,23),(6,25),
                (7,25),(7,29),(8,28),(13,47)):
        if n==4*r+1:
            cycle=fold.walk(r,True)
            def path(x,y):return fold.walk(r,False,((r,x),(2*r,y)))
        else:
            cycle=narrow.build(r,n,True)
            def path(x,y):return narrow.build(r,n,False,(x,y))
        jumps(r,n,cycle,True)
        joins=[(i,j) for i in range(n) for j in range(n) if abs(i-j)==r+1]
        if r>5: joins=[joins[0],joins[-1],joins[len(joins)//2]]
        for x,y in joins:
            W=path(x,y)
            u,v=(r,x),(2*r,y)
            if W.index(u)>W.index(v): W.reverse()
            k,a,b=jumps(r,n,W,False)[0]
            z,d,e=jumps(r,n,W[::-1],False)[0]
            assert (a,b,d,e)==(u,v,v,u) and k+z==len(W)
            counts['ordered']+=2
            if r==4 and n in (16,17) and (x,y)==(0,5):
                assert (k,z)==((80,80) if n==16 else (86,84))
        if r==3:assert len(joins)==18 and len(cycle)==102
    for r,n,kind,message in ((13,47,'parallel','pieces'),(6,22,'label','labels')):
        try:narrow.layout(r,n,0,damage=kind)
        except AssertionError as e:assert e.args[0][0]==message
        else:raise AssertionError('undetected '+kind)
        counts[message]+=1
    # A repeated square that passes every consecutive and closing edge check.
    src=(formal/'Junction13.lean').read_text(encoding='utf8')
    R=[(int(i),int(j)) for i,j in re.findall(r'\((\d+),(\d+)\)',src.split('#[',1)[1].split(']',1)[0])]
    inspect(3,13,R,52,True)
    assert R[2:6]==[(0,8),(3,12),(7,9),(4,5)]
    R[4]=R[2]
    assert len(set(R))==51 and R.index(R[4])==2
    assert all((i-a,j-b) in offsets(3) for (i,j),(a,b) in pairwise(R+R[:1]))
    print('Junctions: all 18 contacts on 10x13 in both directions, 86/84 on 13x17, invalid repeat at 4, altered connectors rejected.')

def controls13():
    board=set(product(range(10),range(13)))
    def nbr(p):return {(p[0]+u,p[1]+v) for u,v in offsets(3)} & board
    for a in (0,1):
        mesh=fold.pieces(3,a)
        def mark(i,j):return 3+i,j+7*((a+i+j)%2)
        contacts={(frozenset([u,v]),w) for u,w,v in mesh}
        for j in (1,3,5):
            pairs=[(mark(1,i),mark(2,2*j-1-i)) for i in (j-1,j)]
            X,Y=[nbr(p)&nbr(q) for p,q in pairs]
            possible=[(x,y) for x,y in product(X,Y) if x!=y]
            if j==3:
                assert not possible and X==Y=={(8-7*a,6)}
            else:
                assert len(possible)==1
                assert all((frozenset(link),aux) in contacts for link,aux in zip(pairs,possible[0]))
                assert {x[1] for x in possible[0]}==({4,11} if j==1 else {1,8})
    print('10x13 simultaneous switches 01/45 accepted, 23 needs one square twice in either family.')

def gap_controls():
    for r,d in [(3,1),(3,2),(4,1),(4,2),(5,1),(5,2),(6,1),(7,2),(8,2),(11,2),(12,2)]:
        n=3*r+1+d
        B=2*(r+1)*n
        factory=plusone if d==1 else plustwo
        C=factory.build(r,True)
        jumps(r,n,C,True)
        inspect(r,n,factory.build(r),B-1)
        unvisited=set(product(range(3*r+1),range(n)))-set(C)
        # On every example each omitted square, of either shade, gives
        # a distinct set retaining all the cycle, with the new square first.
        assert len(unvisited)==(r-1)*n+2 and {sum(x)%2 for x in unvisited}=={0,1}
        legal=offsets(r)
        for x in sorted(unvisited):
            assert not r<=x[0]<=2*r
            i=next(i for i,(s,t) in enumerate(C) if r<=s<=2*r and (x[0]-s,x[1]-t) in legal)
            W=[x]+C[i:]+C[:i]
            inspect(r,n,W,B-1)
            assert set(W)==set(C)|{x}
            counts['spare']+=1
        if r==4 and d==1:
            assert B-1==139
    print('One and two extra columns: retained the entire cycle and tested every omitted first square.')

def exceptions():
    for r in (3,4,5,6,8,10):
        n,m=3*r+3,2*(r+1)*(3*r+3)
        src=(formal/('Bonus'+str(r)+'.lean')).read_text(encoding='utf8')
        seq,inv=re.findall(':= 0x([a-f0-9]+)',src)
        def decode(d,k):
            # Read twelve-bit groups as reversed triples of hex characters.
            padded=d.zfill(3*k)
            assert len(padded)==3*k
            return [int(padded[i:i+3],16) for i in range(len(padded)-3,-1,-3)]
        z=decode(seq,m)
        back=decode(inv,(3*r+1)*n)
        assert all(back[v]==j for j,v in enumerate(z))
        W=[divmod(v,n) for v in z]
        k,u,v=jumps(r,n,W,False)[0]
        if r%2==0:assert any(y%2 and (y<=r or y>=2*r+2) for _,y in (u,v))
        if r==4:assert (k,u,v)==(76,(4,8),(8,13))
        if r!=3:continue
        A=W[7:31][::-1]+[(1,1),W[1],*W[3:7][::-1],(0,0)]+W[31:]
        assert len(A)==96 and set(A)-set(W)=={(1,1),(0,0)}
        assert W[0]==(7,9) and A[0]==(7,7) and A[-1]==(2,9)
        H={(i,j) for i in range(3,7) for j in (1,2,3,8,9,10) if (i+j)%2}
        V={(i,j) for i in (0,1,2,7,8,9) for j in range(4,8) if (i+j)%2==0}
        assert len(H)==len(V)==12
        inner={W[t] for t in range(22,26)}
        for P,deficit in ((W,3),(A,4)):
            assert jumps(r,n,P,False)[0][1:] in [((3,6),(6,10)),((6,10),(3,6))]
            adj={p:set() for p in product(range(10),range(12))}
            for x,y in pairwise(P):
                adj[x].add(y);adj[y].add(x)
            assert all(len(adj[v]&H)==2 for v in V if v[1] not in (4,7))
            assert sum(2-len(adj[v]&H) for v in V)==deficit
            assert {(u,v) for u in inner for v in adj[u]-inner}=={((1,5),(4,1)),((4,9),(7,5))}
        assert adj[7,7]=={(3,10)} and (0,0) in adj[4,3]
    print('All six packed exceptions independently decoded. Both 96-visit boundary controls pass with deficits 3 and 4.')

def reserve(r,key):
    i,j=key
    if r%2==0: x,y=i+1,j+1
    elif (i+j)%2==0:x,y=i+1,j+1-2*(i%2)
    else:x,y=i+2*(j%2)-1,j+1
    z=min(i,x),min(j,y)+(2*r+1)*int((i<x)==(j<y))
    other=z[0]+2*r+1,z[1]+(2*r+1 if z[1]<r else -2*r-1)
    return z,other

def square_family():
    for r in (3,4,5,6):
        n=3*r+1
        for closed in (False,True):
            P,_=diamond.square(r,closed)
            L=2*(r+1)*n-(r if r%2 else 2*r)+(1 if not closed else (-1 if r%2 else -2))
            if not closed:
                if P[1]!=(2*r,2*r if r%2 else r): P.reverse()
                assert P[1]==(2*r,2*r if r%2 else r) and P[-2]==(r,2*r)
                P[0]=(3*r,r-1 if r%2 else 2*r+1)
                P[-1]=(2*r+1,3*r)
            inspect(r,n,P,L,closed)
            if r==4 and not closed:
                assert L==123 and sum(P[0])%2==sum(P[-1])%2==1
                inspect(4,13,P[1:],122)
                assert sum(P[1])%2==0
            keys=list(product(range(r),repeat=2))
            def source(i,j):
                if not (r%2 and j==r-1):return i,j
                return (r,i) if i%2==0 else (i,r)
            free=[reserve(r,source(*a)) for a in keys]
            assert len(set(x for q in free for x in q))==2*r*r
            assert all(z in P and other not in P for z,other in free)
            moves=offsets(r)
            for p,u in free:
                i=P.index(p)
                assert 0<i<L-1 or closed
                for x in [P[i-1],P[(i+1)%L]]:
                    assert (u[0]-x[0],u[1]-x[1]) in moves
            def change(choices):
                D={z:w for z,w in choices}
                W=[D.get(v,v) for v in P]
                inspect(r,n,W,L,closed)
                if not closed:assert (W[0],W[-1])==(P[0],P[-1])
                assert {z for z,w in free if w in W}==set(D)
                return frozenset(W)
            change(free)
            if r==3 and not closed:
                s=[free[keys.index(k)] for k in ((2,2),(1,2))]
                assert s==[((2,2),(9,9)),((1,2),(8,9))]
                assert len({change([s[i] for i in range(2) if bits>>i&1]) for bits in range(4)})==4
                for key in ((2,2),(1,2)):
                    z,w=reserve(r,key)
                    assert w in (P[0],P[-1]) and z in P
                    bad=[w if v==z else v for v in P]
                    assert len(set(bad))==L-1
                    assert all((x-y,a-b) in moves for (x,a),(y,b) in pairwise(bad))
    four=[(3,4),(0,0),(4,3),(7,7)]
    inspect(3,10,four,4,True)
    other=four[:3]+[(1,7)]
    inspect(3,10,other,4)
    assert (2,-3) not in offsets(3)
    print('Squares: fixed ordered tips, r-squared independent switches, colliding unredirected tips rejected. Four-cycle closure control passed.')

if __name__=='__main__':
    test_junction()
    controls13()
    gap_controls()
    exceptions()
    square_family()
    print('READBACK PASS',dict(counts))
