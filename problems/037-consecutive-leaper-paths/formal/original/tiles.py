"""A direct construction at each width divisible by 4r+2.
The vertices stored here are board coordinates, including every outer jump.
"""
from collections import defaultdict

def tiles(r,q,closed=False,*,missing=None,bad_mirror=False,join=None):
    s=2*r+1
    assert r>=3 and q>=1
    neighbors=defaultdict(set)
    def link(u,v):
        assert u!=v and v not in neighbors[u]
        neighbors[u].add(v);neighbors[v].add(u)
    def cut(u,v):
        neighbors[u].remove(v);neighbors[v].remove(u)
        if not neighbors[u]:del neighbors[u]
        if not neighbors[v]:del neighbors[v]
    def between(u,v):
        m,=neighbors[u]&neighbors[v]
        cut(u,m);cut(m,v)
    for a in (0,1):
        def top(x):return r+(a+x)%2,x
        def outer(k,x):return k+s*((k+x-r-a-1)%2),x
        def middle(k,x):
            assert (k+x)%2==a
            return r+k,x
        for b in range(0,2*s*q,s):
            for x in range(s):
                u=top(b+x)
                for y in ((x+r)%s,(x-r)%s):
                    link(u,outer(0,b+y))
            if b and (a,b)!=missing:
                l,v=top(b-r-1),top(b+r)
                x,y=outer(0,b-1),outer(0,b)
                cut(l,x);cut(v,y)
                link(l,y);link(v,x)
        for k in range(2,r+1):
            p=(k+a)%2
            for b in range(0,2*s*q,2*s):
                for j in range(s):
                    x=b+p+2*j
                    y=b+p+2*((j+r)%s)
                    m=outer(k-1,(x+y)//2)
                    link(m,middle(k,x));link(m,middle(k,y))
                t=b if p else b+s
                u=b+1 if p else b+2*r
                between(middle(k-1,t),middle(k-1,t+2*r))
                between(middle(k,u),middle(k,u+2*r))
                for i,x in [(0,r+1),(2*r,r)]:
                    # Reflection interchanges left and right endpoints too.
                    y=b+(x if p else (2*s-1-x if bad_mirror else 3*r+int(i==0)))
                    m=outer(k-1,y)
                    link(m,middle(k-1,t+i));link(m,middle(k,u+i))
    if closed:
        for h,x in [(r,0),(2*r,r+1)]:between((h,x),(h,x+2*r))
        for x in (0,2*r):link((r,x),(2*r,x+r+1))
    else:
        u,v=join or ((r,0),(2*r,r+1))
        for z in (u,v):cut(z,min(neighbors[z]))
        link(u,v)
    start=min(v for v in neighbors if len(neighbors[v])==1+closed)
    walk=[start];old=None
    while True:
        pool=neighbors[walk[-1]]-{old}
        if not pool:break
        new=min(pool)
        if new==start:break
        old=walk[-1];walk.append(new)
        assert len(walk)<=len(neighbors)
    assert len(walk)==len(neighbors),'disconnected'
    return walk
if __name__=='__main__':
    from audit import validate
    from hashlib import sha256
    for r,q in [(3,1),(4,1),(5,2),(6,3),(9,4),(22,1)]:
        for closed in (False,True):
            P=tiles(r,q,closed)
            validate(r,2*q*(2*r+1),P,closed)
            print(r,q,closed,len(P),sha256(repr(P).encode()).hexdigest()[:18])
    try:tiles(3,2,False,missing=(0,14))
    except AssertionError as x:assert x.args==('disconnected',)
    else:raise AssertionError('deleting a seam did not separate tiles')
    print('missing seam rejected')
    try:validate(3,14,tiles(3,1,bad_mirror=True),False)
    except AssertionError as x:assert x.args[0][0]=='move'
    else:raise AssertionError('flawed mirror passed')
    print('flawed mirror rejected')
