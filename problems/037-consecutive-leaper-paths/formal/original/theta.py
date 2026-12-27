"""Board of width 4r+3 built from three end levels and single-level extensions."""
from rotate import finish

def graph(r,a,short=False):
    d=r+1
    s=2*r+1
    n=2*s+1
    # Use the bottom end for the reflected family when r is odd.
    left=a*(1-r%2)
    def level(i):return r-i if r%2 and a else left+i
    aux=set()
    G={}
    def node(i,x):
        b=level(i)
        assert (b+x)%2==a and 0<=x<n and 0<=b<=r
        return r+b,x
    def link(i,x,j,z,y):
        u,v=node(i,x),node(j,z)
        k=min(level(i),level(i+1)) if i==j and i==0 else None
        if i!=j:k=min(level(i),level(j))
        elif i:k=min(level(i),level(i-(1 if i>0 else -1)))
        assert 0<=y<n
        w=k+s*((k+y-r-a-1)%2),y
        assert w not in aux and frozenset((u,v)) not in G,(r,a,i,x,j,z,y)
        aux.add(w)
        G[frozenset((u,v))]=u,w,v
    def cut(i,x,z):
        u,w,v=G.pop(frozenset((node(i,x),node(i,z))))
        aux.remove(w)
    # First two caps. Even rows each side of a common odd row.
    for i in range(r+1):link(0,2*i,0,2*i+2*d,2*i+d)
    link(0,0,1,s,r)
    link(0,2*s,1,s,3*r+2)
    for i in range(1,r+1):
        j=r+i
        link(0,2*i,1,2*i-1,2*i+r if 2*i<=r else 2*i-d)
        link(0,2*j,1,2*j+1,2*j+d if 2*i<=r else 2*j-r)
    for i in range(r+2):link(2,2*i,2,2*i+2*r,2*i+r)
    for i in range(r):
        j=s-i
        y=2*i+d if 2*i<r else 2*i-r
        link(2,2*i,1,2*i+1,y)
        link(2,2*j,1,2*j-1,2*s-y)

    def orbit(b):
        for i in range(s):
            x=2*i+b%2
            z=2*((i+r)%s)+b%2
            link(b,x,b,z,(x+z)//2)
    for b in range(3,r-left+1):
        orbit(b)
        if b%2:
            for i in range(3 if b==3 and r%3==0 and not short else 1):
                x=2*i
                cut(b-1,x,x+2*r)
                cut(b,x+1,x+s)
                link(b-1,x,b,x+1,x+d)
                link(b-1,x+2*r,b,x+s,r if not i else x+3*r+1)
        else:
            cut(b-1,s,2*s-1)
            cut(b,2*r,4*r)
            link(b-1,s,b,2*s,3*r+2)
            link(b,2*s,b,2*r,3*r+1)
            link(b-1,2*s-1,b,4*r,3*r)
    if left:
        orbit(-1)
        i=r-1
        cut(0,2*i,2*i+2*d)
        cut(-1,2*i+1,2*i+2*d+1)
        link(0,2*i,-1,2*i+1,2*i-r)
        link(0,2*i+2*d,-1,2*i+2*d+1,2*i+d+1)
    return list(G.values())

def walk(r,n,closed=False,join=None,short=False):
    assert r>=3 and n==4*r+3
    return finish(r,n,0,graph(r,0,short)+graph(r,1,short),closed,join)

if __name__=='__main__':
    import literal
    for r in [3,4,5,6,7,8,9,10,11,12,13,16,17,27,30]:
        n=4*r+3
        for c in (False,True):
            P=walk(r,n,c)
            literal.test(r,n,P,c,'wide')
        if r%3==0:
            try:walk(r,n,short=True)
            except AssertionError as exc:
                assert exc.args[0][0]==r
                print('shortcut splits',r,exc.args)
            else:raise AssertionError('expected disconnected')
        print(r,'OK',n)
