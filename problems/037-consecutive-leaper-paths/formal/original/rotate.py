"""Short core with a cyclic permutation at the ends, in actual coordinates."""
def divide(r,n):
    E=n-4*r-4
    assert 0<=E<=2*r-2
    if E<2:return E,0
    b=(r+1)//2
    h=min(E//2,r-2)
    ok=lambda k:0<=k<=b and (k==0 or k%3)
    q=next(j for j in range(min(b,h),-1,-1) if ok(j) and ok(h-j))
    return 2*q+(E>2*h),2*(h-q)+(E>2*h+1)

def cap(r,N,a,e,l,t,line):
    # When the outer row is odd, reflect the entire diagram.
    p=(a+e)%2
    if p:l,t=t,l
    def add(i,x,j,turn=False):
        if p:i,x,j=N-1-i,2*N-1-x,N-1-j
        line(min(e,r-1),e,i,x,e if turn else (1 if not e else r-1),j)
    d=r+1
    for i in range(d):
        add(i,2*i+d,i+d,True)
        if i>=d-l//2:
            add(i,2*i-r-1,i-d,True)
            add(i-d,2*i-r-2,i-1)
        else:
            add(i,2*i+r if i<=r//2 else 2*i-r-1,(i-1)%d)
        j=i+d
        if i<(t+1)//2:
            add(j,2*j+r+1,j+d,True)
            add(j+d,2*j+r+2,j)
        else:add(j,2*j+r+1 if j<=r+r//2 else 2*j-r,j)

def between(r,N,a,k,l,t,sw,line):
    omit=set()
    def fringe(width,flip):
        if not width:return
        def j(i):return N-1-i if flip else i
        def reserve(i):
            assert 0<=j(i)<N and j(i) not in omit,(a,k,l,t,i,j(i))
            omit.add(j(i))
        def segment(X,y,Z):
            if flip:X,y,Z=2*N-1-X,2*N-1-y,2*N-1-Z
            def e(x):return k+(x-a-k)%2
            line(k,e(X),X//2,y,e(Z),Z//2)
        if k==1:
            q=width//2
            u=2*r-2*q
            reserve(r)
            for x in range(-width,1):
                v=x if x else 2*r+1
                segment(u,r+x,v)
                u=v
            for i in range(r-q,r):
                reserve(i)
                reserve(i+r+1)
                segment(2*i+1,2*i+r+1,2*i+2*r+2)
                segment(2*i+2,2*i+r+2,2*i+2*r+3)
        else:
            p=(a+k+1+flip)%2
            for z in range(-((width+p)//2),0):
                i=z+r+p
                reserve(i)
                segment(2*i+p,2*i-r,2*z+p)
                segment(2*z+p,2*z+r+1,2*i+1-p)
    fringe(l,False)
    fringe(t,True)
    for h,i,j in sw:
        if h!=k:continue
        assert i not in omit and j not in omit and j-i in (r,r+1),(r,k,l,t,i,j,omit)
        omit.update((i,j))
        for b in [k,k+1]:line(k,b,i,i+j+(a+b)%2,b,j)
    for j in range(N):
        if j not in omit:line(k,k,j,2*j-r if j*2>=r else 2*j+r+1,k+1,j)

def switches(r,N,l,t):
    q,p=l//2,t//2
    if not (q or p):
        for i in range(r):yield 1,i,i+r+1
    else:
        for i in range(p,r-q-1-int(q>0 and p>0)):yield 1 if r==3 else 2,i+1,i+r+2

def links(r,N,a,l,t,caps=cap,offers=switches):
    d=set()
    out=[]
    def line(k,b,i,x,c,j):
        u=(r+b,2*i+(a+b)%2)
        v=(r+c,2*j+(a+c)%2)
        y=k+(2*r+1)*((k+x-r-a-1)%2),x
        assert min(b,c)>=k and max(b,c)<=k+1
        for w in (u,v,y):assert -l<=w[1]<2*N+t,(a,l,t,k,u,y,v)
        assert y not in d,(r,N,a,l,t,u,y,v,next(z for z in out if z[1]==y)) if y in d else None
        d.add(y)
        out.append((u,y,v))
    for e in (0,r):caps(r,N,a,e,l,t,line)
    sw=list(offers(r,N,l,t))
    for k in range(1,r-1):between(r,N,a,k,l,t,sw,line)
    return out

def finish(r,n,l,graph,closed,join=None,cuts=None):
    edges={}
    def add(u,v):
        assert u!=v and v not in edges.get(u,())
        edges.setdefault(u,set()).add(v)
        edges.setdefault(v,set()).add(u)
    def cut(u,v):
        edges[u].remove(v)
        edges[v].remove(u)
        if not edges[u]:del edges[u]
        if not edges[v]:del edges[v]
    for u,y,v in graph:add(u,y);add(y,v)
    assert all(len(s)==2 for s in edges.values())
    if closed:
        if cuts is None:cuts=0,r+1,2*r+2
        x,y,j=cuts
        for h,b in [(r,x),(2*r,y)]:
            u,v=(h,b),(h,b+j)
            z,=edges[u]&edges[v]
            cut(u,z)
            cut(v,z)
        for i in (0,j):add((r,x+i),(2*r,y+i))
    else:
        u,v=join or ((r,0),(2*r,r+1))
        for x in (u,v):cut(x,min(edges[x]))
        add(u,v)
    ends=sorted(u for u in edges if len(edges[u])==1)
    assert len(ends)==2*(not closed)
    path=[min(ends or edges)]
    while True:
        step=edges[path[-1]]-set(path[-2:-1])
        if not step:break
        v=min(step)
        if v==path[0]:break
        path.append(v)
        assert len(path)<=len(edges)
    assert len(path)==len(edges),(r,n,l,closed,len(path),len(edges))
    return [(y,x+l) for y,x in path]

def walk(r,n,closed=False,join=None,split=None):
    N=2*r+2
    l,t=split or divide(r,n)
    return finish(r,n,l,links(r,N,0,l,t)+links(r,N,1,l,t),closed,join)

if __name__=='__main__':
    import literal
    for r in [3,4,5,6,7,8,9,10,11,12,13,16]:
        for s in range(2*r-1):
            n=4*r+4+s
            for c in (False,True):
                P=walk(r,n,c)
                literal.test(r,n,P,c,'wide')
        print(r,'OK',n)
