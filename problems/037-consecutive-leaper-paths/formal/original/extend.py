"""Interacting end chains for an additional two to four step lengths."""
import rotate as core
def split(r,n):
    e=n-4*r-4
    h=e//2
    assert 2*r-1<=e<=4*r
    q=h//2
    return 2*q+e%2,2*(h-q)

def shared(r,N,a,l,t,line):
    q,p=l//2,t//2
    A=r-q
    def add(x,y,z):
        line(1,1+(x-a-1)%2,x//2,y,1+(z-a-1)%2,z//2)
    def chain(w,flip):
        def pos(x):return 2*N-1-x if flip else x
        u=2*r-2*(w//2)
        for j in range(-w,1):
            v=j if j else 2*r+1
            add(pos(u),pos(j+r),pos(v))
            u=v
    chain(l,False)
    chain(t,True)
    for i in range(A,r):
        if i<p:
            add(2*i+1,2*i+r+2,2*i+2*r+3)
            add(2*i+2,2*i+r+3,2*i+2*r+4)
        else:add(2*i+1,2*i+r+2,2*i+2)
    for i in range(p):
        if i>=A:continue
        j=i+r+1
        if p<A and i==p-1:
            add(2*p,2*p+r+1,2*j+1)
            add(2*p+1,2*p+r+2,2*j+2)
        else:add(2*j+1,2*i+r+3,2*j+2)
    for j in range(A):
        if p<A and j==p:continue
        add(2*j,2*j-r if j else r+1,2*j+1)
    for j in range(r+2+p,N):
        add(2*j,2*j+r+1 if j<N-1 else 2*j-r,2*j+1)

def both(r,N,a,l,t):
    out=[]
    used=set()
    def line(k,b,i,x,c,j):
        u=(r+b,2*i+(a+b)%2)
        v=(r+c,2*j+(a+c)%2)
        y=k+(2*r+1)*((k+x-r-a-1)%2),x
        assert min(b,c)>=k and max(b,c)<=k+1
        for w in (u,v,y):assert -l<=w[1]<2*N+t,(r,a,l,t,k,u,y,v)
        assert y not in used,(r,N,a,l,t,u,y,v,next(z for z in out if z[1]==y)) if y in used else None
        used.add(y)
        out.append((u,y,v))
    for e in (0,r):core.cap(r,N,a,e,l,t,line)
    shared(r,N,a,l,t,line)
    for k in range(2,r-1):core.between(r,N,a,k,l,t,[],line)
    return out
def walk(r,n,closed=False,join=None):
    N=2*r+2
    l,t=split(r,n)
    return core.finish(r,n,l,both(r,N,0,l,t)+both(r,N,1,l,t),closed,join)

if __name__=='__main__':
    import literal
    for r in [3,4,5,6,7,8,9,10,11,12,13,16]:
        for e in range(2*r-1,4*r+1):
            n=4*r+4+e
            for c in (False,True):
                P=walk(r,n,c)
                literal.test(r,n,P,c,'wide')
        print(r,'OK',n)
