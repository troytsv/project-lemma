"""Fold the columns at 2r+1. Exactly one position appears just once."""
from collections import defaultdict

def pieces(r,a,loose=False,corrupt=False):
    m=2*r
    s=m+1
    edges=[]
    seen=set()
    def h(k,i):return r+k,i+s*((a+k+i)%2)
    def v(k):return r+k,m
    def link(k,u,y,w):
        z=k+s*((k+y-r-a-1)%2),y
        assert z not in seen,(k,z)
        seen.add(z);edges.append((u,z,w))
    def cross(k,j):
        assert 1<=j<m and j!=r
        for u in (j-1,j):
            p=h(k,u);q=h(k+1,2*j-1-u)
            y=r+j
            if j<r and p[1]>=s:y+=s
            if j>r and p[1]<s:y-=s
            link(k,p,y,q)
    def extra(k):
        z=k+(k+a)%2
        for t in [k,k+1]:
            link(k,h(t,0),r if t==z else 3*r+1,v(z))
    group=list(range(m))
    def root(i):
        while group[i]!=i:
            group[i]=group[group[i]]
            i=group[i]
        return i
    def join(i,j):
        u,w=root(i),root(j)
        group[u]=w
        return u!=w
    for e in [0,r]:
        k=min(e,r-1)
        gap=loose and e==r
        # Matching boundary j has ends j-1,j.
        turn=set(range(1 if r%2 or gap else 2,m,2))
        if gap:turn.remove(r+1)
        swap=set(range(2 if r%2 or gap else 1,m,2))
        swap.discard(r)
        f=list(range(m))
        for j in swap:
            cross(k,j)
            f[j-1],f[j]=j,j-1
        for j in turn:
            link(k,h(e,j-1),r+j,h(e,j));join(f[j-1],f[j])
        if r%2 or gap:
            extra(k)
            link(k,h(k,m-1),3*r,h(k+1,m-1))
            if gap:
                for j in [r-1,r]:link(k,h(k,j),r+j+1,h(k+1,j))
        else:
            t=k+(a+k)%2
            link(k,h(e,0),r,v(t))
            link(k,h(e,m-1),3*r,v(t))
            join(f[0],f[-1])
    for k in range(1,r-1):
        used=set()
        for i in range(k%2 or 2,m,2):
            if i!=r and join(i-1,i):
                used.update((i-1,i))
                cross(k,i)
        if not k%2:
            t=k+(a+k)%2
            if t not in (1,r-1):
                assert 0 not in used
                extra(k)
                used.add(0)
        for j in range(m):
            if j not in used:link(k,h(k,j),r+j,h(k+1,j))
    assert len({root(i) for i in range(m)})==1,(r,a,loose,group)
    return edges

def close(r,links,closed,join=None):
    graph=defaultdict(set)
    def add(u,v):
        assert u!=v and u not in graph[v]
        graph[u].add(v)
        graph[v].add(u)
    def cut(u,v):
        graph[u].remove(v);graph[v].remove(u)
        if not graph[u]:del graph[u]
        if not graph[v]:del graph[v]
    for u,w,v in links:add(u,w);add(w,v)
    if closed:
        step=2*r+2*(r%2)
        for h,x in [(r,0)]+([(2*r,r+1)] if r%2 else []):
            v,w=(h,x),(h,x+step)
            y,=graph[v]&graph[w]
            cut(v,y);cut(w,y)
        for x in (0,step):add((r,x),(2*r,x+r+1))
    else:
        u,v=join or ((r,0),(2*r,r+1))
        for z in [u,v]:cut(z,min(graph[z]))
        add(u,v)
    assert all(len(t) in (1,2) for t in graph.values())
    ends=[v for v in graph if len(graph[v])==1]
    assert len(ends)==2*(not closed)
    w=[min(ends or graph)]
    while True:
        steps=graph[w[-1]]-set(w[-2:-1])
        if not steps or min(steps)==w[0]:break
        w.append(min(steps))
        assert len(w)<=len(graph)
    assert len(w)==len(graph),(r,closed,len(w),len(graph))
    return w

def walk(r,closed=False,join=None):
    return close(r,pieces(r,0)+pieces(r,1,closed and r%2==0),closed,join)

if __name__=='__main__':
    import literal
    for r in [3,4,5,6,7,8,10,11,12,19,20,27,30]:
        for c in (False,True):
            w=walk(r,c)
            literal.test(r,4*r+1,w,c,'wide')
        print(r,'OK',len(w))
