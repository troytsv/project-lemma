"""A path and a cycle one column past the square."""
from collections import defaultdict
from itertools import pairwise,product
def opposite(h,trim=False):
    # Odd sum, (2h+1) by (2h-1). Northeast to southwest.
    if h==1:
        assert not trim
        return [(1,0)]
    a=[(1-x%2,x) for x in range(2*h-2,0,-1)]+[(y,1-y%2) for y in range(1,2*h-1)]
    b=[(2*h-y,2*h-2-x) for y,x in reversed(a)]
    if trim:a=[p for p in a if p not in ((0,1),(1,0))]
    if h==2:return a+b[1:]
    return a+[(y+2,x+2) for y,x in reversed(opposite(h-2))]+b
def side(h):
    # Odd sum square, (2h+1) on a side. (0,1) to (2h-1,0).
    if h==1:return [(0,1),(1,2),(2,1),(1,0)]
    a=[(0,1)]+[(y,1-y%2) for y in range(1,2*h-1)]
    b=( [(1-x%2,x) for x in range(2,2*h)]
       +[(y,2*h-1+y%2) for y in range(1,2*h)]
       +[(2*h-1+x%2,x) for x in range(2*h-1,-1,-1)])
    mid=[] if h==2 else [(y+2,x+2) for y,x in reversed(side(h-2))]
    return a+mid+b
def mate(r):
    n=3*r+2
    return lambda u:(3*r-u[0],u[1] if r%4==3 else n-1-u[1])
def first(r):
    s=2*r+1;m=r+1
    def H(k,i):return (k+r,i+s*((k+i)%2))
    def V(l,x):return l+s*((r+l+x+1)%2),x
    def core(z):
        k,j=z
        return H(k//2,j//2+1) if j%2 else V(k//2,r+1+j//2)
    def Z(side,k):return H(k,0 if side==0 else r)
    def U(k,i):return k+r,m+i
    def X(side,k):return U(k,0 if side else r-1)
    E=[]
    def chain(w):E.extend(pairwise(w))
    def attach(b,k,l):
        z=r+b*m
        w=z+(1-2*b)*s if l!=k else z
        chain([Z(b,k),V(min(k,l),w),X(b,l)])
    def rail(b,gaps):
        for k in range(r):
            if k not in gaps:chain([Z(b,k),V(k,r+b*m),Z(b,k+1)])
    if r%4==3:
        p=[(1-x%2,x) for x in range(1,2*r-1)]
        q=[(1,0)]+[(i+2,j) for i,j in side(r-1)]
    else:
        p=[(0,1),(1,0)]
        q=opposite(r,True)
    for w in [p,q]:chain(list(map(core,w)))
    for z,b,k in [((1,0),0,0),((1,2*r-2),1,0),((2*r-1,0),0,r)]:
        chain([core(z),Z(b,k)])
    if r%2==0:
        # Upper right port goes to the flexible end in level 0.
        cells=[(0,r-1)]+opposite(r//2)
        for (y,x),(v,w) in pairwise(cells):
            chain([U(y,x),V(min(y,v),m+min(x,w)-r),U(v,w)])
        rail(1,set())
        attach(1,r,r-1)
        gaps=set(range(1,r,2))
        rail(0,gaps)
        for k in range(2,r+1,2):
            attach(0,k-1,k)
            chain([Z(0,k),V(k-1,r),X(0,k)])
    else:
        for k in range(0,r,2):
            for j in range(r-1):
                chain([U(k+j%2,j),V(k,m+j-r),U(k+1-j%2,j+1)])
        for b in (0,1):
            free=(b==int(r%4==3))
            contacts=list(range(2*int(free),r,2))
            lost=set()
            for t,i in enumerate(contacts):
                if t%2:attach(b,i-1,i)
                elif t==len(contacts)-1:
                    assert b
                    attach(b,r,i)
                else:
                    attach(b,i,i)
                    lost.add(i)
            rail(b,lost)
    return E,H(0,1),X(int(r%4==3),0)
def tour(r,n,closed,E,s,t,F,diagnostic=False):
    # s pairs with F(t), t with F(s).
    adj=defaultdict(set)
    def put(u,v):
        assert 0<=u[0]<=3*r and 0<=u[1]<n
        assert {abs(x-y) for x,y in zip(u,v)}=={r,r+1},(u,v)
        assert u not in adj[v],(u,v)
        adj[u].add(v);adj[v].add(u)
    for u,v in E:put(u,v);put(F(u),F(v))
    put(s,F(t));put(t,F(s))
    assert all(len(v)==2 for v in adj.values()),[(z,v) for z,v in adj.items() if len(v)!=2][:10]
    w=[s]
    while True:
        v=min(adj[w[-1]]-set(w[-2:-1]))
        if v==s:break
        w.append(v);assert len(w)<=len(adj)
    assert len(w)==len(adj)==2*(r+1)*n-2,(r,len(w),len(adj))
    if closed:return w
    return augment(r,n,w)
def augment(r,n,w):
    S=set(w)
    for i,(y,x) in enumerate(w):
        if not r<=y<=2*r:continue
        for a,b in product((-1,1),repeat=2):
            for p,q in [(r,r+1),(r+1,r)]:
                u,v=y+a*p,x+b*q
                if (0<=u<=3*r and 0<=v<n and (u,v) not in S):
                    assert not r<=u<=2*r
                    route=w[i:]+w[:i]
                    if r<=route[-1][0]<=2*r:route[1:]=route[:0:-1]
                    assert not r<=route[-1][0]<=2*r
                    return [(u,v)]+route
    raise AssertionError('no fresh neighbour')
def build(r,c=False):return tour(r,3*r+2,c,*first(r),mate(r))
if __name__=='__main__':
    import literal,traceback
    for r in [3,4,5,6,7,8,9,11,12,14,15,17,18,20,27,37]:
        try:
            for c in (False,True):
                w=build(r,c)
                l,t,S=literal.read(r,3*r+2,w,c)
                assert len(l)==2*(r+1)*(3*r+2)-1-c and len(t)==2
            print('ok',r)
        except Exception as e:print('failed',r,traceback.extract_tb(e.__traceback__)[-1].lineno,repr(e))
