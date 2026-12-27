"""A construction with an unpaired strip and two folded ends.
All two-step links carry physical auxiliary coordinates. No optimization.
"""
from collections import defaultdict
from itertools import pairwise


def wrap(x):
    """Odd coordinate sum in an (x+2) by x box. Ends at (1,x-1),(3,x-1).
    The base of width 1 has a single vertex with two free incidences."""
    assert x>0 and x%2
    if x==1:return [(1,0)]
    if x==3:return [(1,2),(0,1),(1,0),(2,1),(3,0),(4,1),(3,2)]
    # Follow the long way around the outside from (1,x-1) to (4,x-2).
    a=[(1-i%2,x-1-i) for i in range(x-1)]
    b=[(k,1-k%2) for k in range(1,x+1)]
    c=[(x+1-j%2,1+j) for j in range(x-1)]
    d=[(k,x-2+k%2) for k in range(x-1,3,-1)]
    return a+b+c+d+[(k+2,j+2) for k,j in reversed(wrap(x-4))]+[(2,x-2),(3,x-1)]

def transverse(r,m,t,a):
    def pair(k):
        return [(k+(k+a+x)%2,x) for x in range(m,m+t)]
    if r%2:
        if m==r+3 and (r+1)%4:
            assert not a
            # Toggle a diagonal of the unpaired strip to set the end parities.
            yield pair(0)[:1]
            for k in range(0,t-1,2):
                yield pair(k+2)[:k+3]+pair(k)[k+1:]
            yield pair(t+1)
        else:
            for k in range(0,r+1,2):yield pair(k)
        return
    b=2
    for k in range(0,b,2):yield pair(k)
    if t%2==0:
        # Low end odd, high end even, with the whole diagram reflected if a=1.
        h=t+1
        def col(j):return m+t-1-j if a else m+j
        w=t
    elif not a:
        h=t
        for k in range(b,b+h,2):yield [(k,m)]
        def col(j):return m+1+j
        w=t-1
    else:
        h=t+2
        yield [(b+k,m+j) for k,j in wrap(t)]
        w=0
    if w:
        yield [(b,col(w-1))]+[(b+k,col(j)) for k,j in wrap(w-1)]+[(b+2,col(w-1))]
        for k in range(b+4,b+h,2):yield [(k,col(w-1))]
    for k in range(b+h,r+1,2):yield pair(k)

def layout(r,n,a,trace=False,damage=''):
    s=2*r+1
    m=n-s
    t=s-m
    D=m-r
    assert t>=2 and D>=3,(r,n,m,t,D)
    if D==3 and a:
        flip=lambda z:(3*r-z[0],n-1-z[1])
        return [(flip(u),flip(z),flip(v)) for u,z,v in layout(r,n,0,trace,damage)]
    W=[]
    def H(k,i):return r+k,i+s*((a+k+i)%2)
    def U(k,x):
        assert m<=x<s and (x+k)%2==a
        return r+k,x
    def save(k,u,y,v):
        assert r+k<=u[0]<=r+k+1 and r+k<=v[0]<=r+k+1,(k,u,y,v)
        assert 0<=y<n
        G=k+s*((k+y-r-a-1)%2),y
        assert abs(u[1]-y) in (r,r+1) and abs(v[1]-y) in (r,r+1),(k,u,y,v)
        W.append((u,G,v))
    def cross(k,j):
        assert j<D or j>r
        for i in (j-1,j):
            u,v=H(k,i),H(k+1,2*j-1-i)
            assert u[1]//s==v[1]//s
            y=r+j
            if j<D and u[1]>=s:y+=s
            if j>r and u[1]<s:y-=s
            save(k,u,y,v)
    def turn(k,e,j):save(k,H(e,j-1),r+j,H(e,j))
    def att(side,k,i,b):
        x=m if side else s-1
        z=m-1 if side else 0
        y=r+(m if side else 0)
        if i!=b:y+=(-s if side else s)
        save(k,H(i,z),y,U(b,x))
    # Paths on the remaining checkerboard. A singleton has two slots.
    P=[[],[]]
    singles=set()
    for path in transverse(r,m,t,a):
        if len(path)==1:singles.add(path[0])
        for u,v in pairwise(path):
            assert abs(u[0]-v[0])==abs(u[1]-v[1])==1,(u,v)
            save(min(u[0],v[0]),U(*u),min(u[1],v[1])-r,U(*v))
        for k,x in (path[0],path[-1]):
            assert x in (m,s-1)
            P[int(x==m)].append(k)
    for p in P:p.sort()
    F=(0 if D==3 else 1 if not a else (r+len(P[0]))%2)
    flags=[(F,(F+m)%2)]
    flags.append(tuple((w+len(p))%2 for p,w in zip(P,flags[0])))
    lost=defaultdict(set)
    for side,p in enumerate(P):
        z=m-1 if side else 0
        j=m-1 if side else 1
        # One exposed end of a boundary strand amounts to taking the
        # outermost available free incidence.
        if flags[0][side]:
            b=p.pop(0)
            assert b<=1
            att(side,0,0,b)
        if flags[1][side]:
            b=p.pop()
            assert b>=r-1
            att(side,r-1,r,b)
        assert len(p)%2==0
        for u,v in zip(p[::2],p[1::2]):
            if u==v:
                assert (u,m if side else s-1) in singles
                att(side,u,u,u);att(side,u,u+1,u)
                lost[u].add(z)
            else:
                assert (v-u)%2==0
                att(side,u,u,u);att(side,v-1,v-1,v)
                for k in range(u,v-1):lost[k].add(z)
                # Pick up each pair of stranded boundary vertices by the next
                # strand from the inside. No new label on a central interface.
                for k in range(u+1,v-2,2):
                    assert k>=(1 if D==3 else 2) and k<r-1
                    lost[k].add(m-2 if side else 1)
                    cross(k,j)
                    save(k,H(k,z),r+m if side else r,H(k+1,z))
    caps=[]
    block={}
    for end,(f,g) in enumerate(flags):
        A=D-1-(D-1-f)%2
        B=r+(r+1-f)%2
        if end and A+B==sum(caps[0]) and damage!='parallel':A-=2
        caps.append((A,B))
        assert A>=0 and m-B>=(2 if D==3 else 3) and (B-A)%2
        e=end*r
        k=end*(r-1)
        def layer(d):return k-d if end else k+d
        def level(d):return e-d if end else e+d
        for j in list(range(f+1,A,2))+list(range(B+2,m-g,2)):
            turn(k,e,j)
        for j in list(range(A,0,-2))+list(range(B+1,m,2)):
            cross(k,j)
            assert not lost[k]&{j-1,j}
            lost[k].update((j-1,j))
        for d in range((B-A+1)//2):
            h=layer(d);b=A+d;c=B-d
            assert h not in block
            block[h]=b
            for j in range(b+1,c+1):
                turn(h,level(d),j)
            lost[h].update(range(b+1,c))
    # A straight strand through a free slot not already assigned.
    straight={}
    for k in range(r):
        pivot=block.get(k,r)
        for i in range(m):
            if i not in lost[k]:
                straight[k,i]=len(W)
                save(k,H(k,i),r+i+int(i>pivot),H(k+1,i))
    def joiners():
        for j in range(2,D):
            for b in (j,m-j):
                h=1+j%2
                if D==3 and ((h,b) not in straight or (h,b-1) not in straight):
                    assert r==5 and b==2
                    h+=1
                yield h,b
        for k in range(2,r-1):
            for b in (1,m-1):
                if (k,b) in straight and (k,b-1) in straight:
                    yield k,b
    root={}
    def get(i):
        root.setdefault(i,i)
        while i!=root[i]:
            root[i]=root[root[i]];i=root[i]
        return i
    def merge(u,v):
        i,j=get(u),get(v)
        if i==j:return False
        root[i]=j
        return True
    for u,_,v in W:merge(u,v)
    before=len({get(u) for u in root})
    used=set()
    switches=[]
    for k,j in joiners():
        assert (k,j) in straight and (k,j-1) in straight,(r,n,a,k,j,flags)
        assert not used&{(k,j),(k,j-1)}
        used.update(((k,j),(k,j-1)))
        if merge(H(k,j),H(k,j-1)):
            W[straight[k,j]]=W[straight[k,j-1]]=None
            cross(k,j)
            switches.append((k,j))
    if trace:
        print('trace',r,n,a,flags,caps,before,before-len(switches),switches[:4])
    assert len(switches)==before-1,('pieces',r,n,a,flags,caps,before-len(switches))
    ans=[row for row in W if row]
    if damage=='label':
        ans[0]=(ans[0][0],ans[1][1],ans[0][2])
    assert len({row[1] for row in ans})==len(ans),('labels',r,n,a)
    return ans

def build(r,n,c=False,jump=None,trace=False):
    a=layout(r,n,0,trace)
    b=layout(r,n,1,trace)
    G=defaultdict(set)
    def add(u,v):G[u].add(v);G[v].add(u)
    for u,z,v in a+b:add(u,z);add(v,z)
    assert all(len(g)==2 for g in G.values()),[(z,g) for z,g in G.items() if len(g)!=2][:4]
    def cut(u,v):
        G[u].remove(v)
        G[v].remove(u)
        if not G[v]:del G[v]
    if c:
        start=0 if n==3*r+4 else 2
        span=2*r+2 if not start else 2*r
        for y,x in [(r,start),(2*r,start+r+1)]:
            u=(y,x);v=(y,x+span)
            z,=G[u]&G[v]
            cut(u,z);cut(v,z)
        for x in (start,start+span):
            add((r,x),(2*r,x+r+1))
    else:
        x,y=jump or (0,r+1)
        u,v=(r,x),(2*r,y)
        for z in u,v:cut(z,min(G[z]))
        add(u,v)
    ends=[z for z,g in G.items() if len(g)==1]
    assert len(ends)==2*(not c)
    w=[min(ends or G)]
    while True:
        g=G[w[-1]]-set(w[-2:-1])
        if not g or min(g)==w[0]:break
        w.append(min(g))
        assert len(w)<=len(G)
    assert len(w)==len(G),'disconnected'
    return w

if __name__=='__main__':
    import literal,sys
    for r,t in [(12,2),(12,3),(13,4),(14,5),(15,6),(16,7),(17,8),(18,9),(20,10),
                (21,11),(22,11),(23,9),(24,13),(24,12),(24,15),(27,2),(30,21),(43,34)]:
        n=4*r+2-t
        for c in (False,True):
            w=build(r,n,c,trace=not c)
            literal.test(r,n,w,c,'wide')
        print('ok',r,t,n,len(w))
