"""Literal (r,r+1) paths and cycles on the square of side 3r+1.
All endpoints and adjacencies are reconstructed from public integer parameters.
"""
from collections import defaultdict
from itertools import pairwise,product

def wings(r,chi,closed):
    # Each H or V boundary site in a route has one prescribed exit.
    adj=defaultdict(set)
    def link(a,b):
        assert a!=b and b not in adj[a],(a,b)
        adj[a].add(b)
        adj[b].add(a)
    def cut(a,b):
        adj[a].remove(b);adj[b].remove(a)
    def add(route):
        for a,b in pairwise(route):link(a,b)
    def row(t,flip=False):
        v=[(z,2*t+1+z) for z in range(2*(r-t))]
        return [(y,x) for x,y in v] if flip else v
    def zig(A,B):
        assert len(A)==len(B) and len(A)%2==0
        return [v for j in range(0,len(A),2) for v in (A[j],B[j],B[j+1],A[j+1])]
    if r%2 and not chi:
        # Concentric rings. A port connects inwards to the previous port.
        for h in range(r,0,-2):
            layer=(r-h)//2
            def point(j,z):
                x,y=z%2,1+z
                for _ in range(j%4):x,y=y,2*h-x
                return x+2*layer,y+2*layer
            if h==1:
                if closed:
                    add([point(layer,0),point(layer+1,0)])
                    add([point(layer+2,0),point(layer+3,0)])
                else:add([point(j,0) for j in [0,3,2,1]])
                continue
            for j in range(4):
                first=int(closed or j<2)
                add([point(j,z) for z in range(first,2*h-1)]+[point(j+1,0)])
                if first:
                    x,y=point(j,1)
                    link((x,y),(x+[1,1,-1,-1][j],y+[1,-1,-1,1][j]))
    else:
        start=int(r%2 or not chi)
        for flip in [0,1]:
            for t in range(start,r,2):
                A=row(t,flip)
                if t==r-1:add(A)
                else:add(A[:1]+zig(A[1:-1],row(t+1,flip))+A[-1:])
        if start:
            A=row(0);B=row(0,1)
            if r%2 or not closed:
                add(A+B[::-1]+A[:1])
                # Join the two central rows to the first positive strip.
                u,v=row(1)[:2]
                cut(u,v);cut(A[1],A[2])
                link(u,A[1]);link(v,A[2])
            else:add(zig(B[:-2],A[:-2])+[B[-2],A[-2],A[-1]])
    assert all(len(x) in (1,2) for x in adj.values())
    return adj

def square(r,closed=False,*,bits=0,flip_inner=False,remove_exit=False):
    assert r>=3
    S=2*r+1
    nbr=defaultdict(set)
    def join(u,v):
        assert v not in nbr[u] and u!=v,(u,v)
        nbr[u].add(v);nbr[v].add(u)
    def pivot(i,j):return r+i,r+j
    def jumps(u,v):return {abs(a-b) for a,b in zip(u,v)}=={r,r+1}
    choices=[]
    def run(cells):
        for a,b in pairwise(cells):
            i,j=map(min,zip(a,b))
            u,v=pivot(*a),pivot(*b)
            options=[(x,y) for x,y in product([i,i+S],[j,j+S])
                         if jumps(u,(x,y)) and jumps((x,y),v)]
            assert len(options)==2 and not any(w in nbr for w in options)
            w=options[(bits>>len(choices))&1]
            choices.append(tuple(options))
            join(u,w);join(w,v)
    if r%2:
        for v in range(0,r+1,2):
            run([(t,v+t%2) for t in range(r+1)])
            run([(v+1-t%2,t) for t in range(r+1)])
    else:
        for i in range(-r,r+1):
            run([(t,t+i) for t in range(max(0,-i),1+min(r,r-i))])
    for chi in [0,1]:
        graph=wings(r,chi,closed)
        def site(u):
            i,j=u[0]//2,u[1]//2
            if u[0]%2:return i+S*((1-chi-r-i-j)%2),r+j
            return r+i,j+S*((chi-r-i-j)%2)
        def mate(u):
            x,y=site(u)
            if u[0]%2:
                assert y in (r,2*r)
                return (x+r+1 if x<r else x-r-1),3*r-y
            assert x in (r,2*r)
            return 3*r-x,(y+r+1 if y<r else y-r-1)
        if flip_inner and r%2 and not chi and closed:
            pts=[(r-1,r),(r,r+1),(r+1,r),(r,r-1)]
            shifted=[(x,y) for x,y in zip(pts,pts[1:]+pts[:1])]
            for x,y in shifted:
                if y in graph[x]:
                    graph[x].remove(y);graph[y].remove(x)
                else:graph[x].add(y);graph[y].add(x)
        for u,Z in graph.items():
            for v in Z:
                if u<v:join(site(u),site(v))
            if len(Z)==1:
                if remove_exit:
                    remove_exit=False
                    continue
                join(site(u),mate(u))
    if not closed:
        for i,j in [(r,r) if r%2 else (r,0),(0,r)]:
            p=pivot(i,j)
            assert len(nbr[p])==1
            cand=sorted((x,y) for x,y in product([0,r-1,S,3*r],repeat=2)
                    if jumps((x,y),p) and (x,y) not in nbr)
            assert cand
            join(p,cand[0])
    assert all(1<=len(d)<=2 for d in nbr.values())
    ends=sorted(u for u,d in nbr.items() if len(d)==1)
    assert len(ends)==2*(not closed),'ends'
    walk=[min(ends or nbr)]
    while True:
        avail=nbr[walk[-1]]-set(walk[-2:-1])
        if not avail:break
        v=min(avail)
        if v==walk[0]:break
        walk.append(v)
        assert len(walk)<=len(nbr),'loop'
    assert len(walk)==len(nbr),'disconnected'
    return walk,choices

if __name__=='__main__':
    from check import check
    from hashlib import sha256
    for r in [3,4,5,6,7,8,9,10,15,16]:
        for c in [False,True]:
            h=3*r+1
            P,opts=square(r,c)
            m,k=check(r,h,P)
            if c:assert {abs(x-y) for x,y in zip(P[0],P[-1])}=={r,r+1}
            gap=2*h*(r+1)-len(P)
            print(r,c,h,len(P),gap,len(opts),sha256(repr(P).encode()).hexdigest()[:16])
            assert gap==(r-1+2*c if r%2 else 2*r-1+3*c)
