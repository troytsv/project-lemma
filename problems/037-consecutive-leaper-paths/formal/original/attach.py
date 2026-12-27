"""Join at an arbitrary chosen layer. Short proof for unlimited widths.
No generator from Woven or Tiles. All edges are between physical cells."""
from collections import defaultdict

def tab(r,a,k,wrong=False):
    """One alternating cycle in colour family a, at width 4r+2.
    Exposes mark-to-auxiliary links of horizontal length r at both sides of layer k.
    a is measured from column zero within the tile."""
    s=2*r+1
    w=2*s
    assert 0<=k<r
    D=defaultdict(set)
    def mark(i,x):
        assert 0<=x<w and 0<=i<=r and (i+x)%2==a
        return r+i,x
    def side(j,x):
        assert 0<=x<w and 0<=j<r
        return j+s*((a+r+j+x+1)%2),x
    def place(u,v):
        assert v not in D[u]
        D[u].add(v)
        D[v].add(u)
    def erase(u,v):
        D[u].remove(v)
        D[v].remove(u)
        if not D[v]:del D[v]
    pair=lambda x:mark(k+(k+a+x)%2,x)
    for b in (0,s):
        for x in range(s):
            for d in (r,-r):place(pair(b+x),side(k,b+(x+d)%s))
    erase(pair(r),side(k,2*r))
    erase(pair(3*r+1),side(k,s))
    place(pair(r),side(k,s))
    place(pair(3*r+1),side(k,2*r))
    for sign,path in [(-1,range(k-1,-1,-1)),(1,range(k+2,r+1))]:
        for i in path:
            prev=i-sign
            l=min(i,prev)
            p=(a+i)%2
            for j in range(s):
                x=2*j+p
                z=2*((j+r)%s)+p
                y=side(l,(x+z)//2)
                place(mark(i,x),y)
                place(mark(i,z),y)
            flip=bool((prev+r+a)%2)
            def pos(x):return w-1-x if flip else x
            x,z=pos(r),pos(3*r+2)
            u,v=pos(r+1),pos(3*r+3)
            A,B=mark(prev,x),mark(prev,z)
            C,E=mark(i,u),mark(i,v)
            y,=D[A]&D[B]
            erase(A,y);erase(B,y)
            t=side(l,(u+v)//2)
            erase(C,t);erase(E,t)
            g=side(l,pos(0 if not wrong else 1))
            place(A,g);place(C,g)
            place(B,t);place(E,t)
    assert all(len(a)==2 for a in D.values())
    for x in (0,w-1):
        y=r if not x else w-1-r
        assert side(k,y) in D[pair(x)]
    out=[(a,z,b) for z,q in D.items() if not(r<=z[0]<=2*r) for a,b in [sorted(q)]]
    assert len(out)==s*(r+1)
    return out

def offer(r,N,l,t):
    import rotate
    for k,u,v in rotate.switches(r,N,l,t):
        yield k,u,r if l==t==u==0 else v

def core(r,n):
    """Two families, exposed layer of each, and the final closure data."""
    import rotate,extend,theta
    assert 4*r+2<=n<=8*r+4
    if n==4*r+2:
        return [tab(r,a,1) for a in (0,1)],[1,1],(0,r+1,2*r)
    if n==4*r+3:
        return [theta.graph(r,a) for a in (0,1)],[0,r-1 if r%2 else 1],(0,r+1,2*r+2)
    W=2*r+2
    short=n<=6*r+2
    l,t=(rotate.divide if short else extend.split)(r,n)
    def family(a):
        f=(a+l)%2
        z=rotate.links(r,W,f,l,t,offers=offer) if short else extend.both(r,W,f,l,t)
        return [tuple((y,x+l) for y,x in triple) for triple in z]
    return [family(a) for a in (0,1)],[1,1],(l,l+r+1,2*r+2)

def attach(r,n,closed=False,jump=None,skip=None):
    import rotate
    w=4*r+2
    q,b=divmod(n,w)
    assert q>=1
    base=w+b
    fam,where,cuts=core(r,base)
    triples=[]
    for a in (0,1):
        k=where[a]
        G=defaultdict(set)
        def append(T,d):
            for u,z,v in T:
                G[z[0],z[1]+d].update([(u[0],u[1]+d),(v[0],v[1]+d)])
        append(fam[a],n-base)
        template=tab(r,a,k)
        for b in range(n-base,0,-w):
            append(template,b-w)
            # Both removed edges live at the actual seam. No implicit renaming.
            def ports(x,y):
                return (r+k+(x+a+k)%2,x),(k+(2*r+1)*((r+k+y+a+1)%2),y)
            x,g=ports(b,r+b)
            y,h=ports(b-1,b-r-1)
            assert x in G[g] and y in G[h]
            if (a,b)!=skip:
                G[g].remove(x);G[h].remove(y)
                G[g].add(y);G[h].add(x)
        for z,(x,y) in G.items():triples.append((x,z,y))
    a,b,c=cuts
    t=n-base
    j=None if jump is None else ((r,jump[0]),(2*r,jump[1]))
    return rotate.finish(r,n,0,triples,closed,j,(a+t,b+t,c))

if __name__=='__main__':
    import literal,sys
    from collections import Counter
    C=Counter()
    if sys.argv[1]=='layers':
        for r in [3,4,5,7,10,12,17,22]:
            for a in range(2):
                for k in range(r):
                    J=tab(r,a,k)
                    links=defaultdict(set)
                    for u,z,v in J:
                        for x in (u,v):
                            links[x].add(z)
                            links[z].add(x)
                    P=[min(links)]
                    while True:
                        u=min(links[P[-1]]-set(P[-2:-1]))
                        if u==P[0]:break
                        P.append(u)
                        assert len(P)<=len(links)
                    assert len(P)==(4*r+2)*(r+1)
                    n=4*r+2
                    positions=set(P)
                    assert all((r+j,x) in positions for j in range(r+1) for x in range(n) if (j+x)%2==a)
                    literal.read(r,n,P,True)
                    C['layer cycles']+=1
            print(r,'both families at all layers')
    else:
        for r in map(int,sys.argv[2:]):
            w=4*r+2
            for b in sorted(set([0,1,2,3,4,5,r,2*r,2*r+1,2*r+2,2*r+3,3*r,4*r+1])):
                for c in [False,True]:
                    n=w*(2+(b%3))+b
                    x=0 if b%2 else w-1
                    j=None if c else (x,x+r+1)
                    P=attach(r,n,c,j)
                    L,M,_=literal.test(r,n,P,c,'wide')
                    if j:
                        h,=M
                        assert {P[h],P[h-1]}=={(r,x),(2*r,x+r+1)}
                    literal.read(r,n,[(x,y) for y,x in reversed(P)],c,True)
                    C['cycle' if c else 'path']+=1
                    C['visits']+=len(L)
            print('core cases',r)
        for a in (0,1):
            try:attach(3,29,skip=(a,14))
            except AssertionError as ex:
                assert ex.args[0][:4]==(3,29,0,False),ex
                C['rejected missing joins']+=1
            else:raise AssertionError('missing join')
        for changed in [False,True]:
            # The incorrect auxiliary still passes a degree check. Read actual moves.
            T=tab(4,1,2,changed)
            illegal=0
            for u,z,v in T:
                try:literal.read(4,18,[u,z,v])
                except ValueError as ex:
                    assert ex.args[0]=='move'
                    illegal+=1
            assert illegal==(4-1 if changed else 0),illegal
            C['rejected shifted links' if changed else 'accepted unshifted links']+=illegal or len(T)
    print(C)
