"""Cycles meeting the bound two columns past square. No instance search."""
from itertools import pairwise
from collections import defaultdict
from plusone import opposite,side,augment
from narrow import wrap
class Fan:
    def __init__(self,r,a=0):
        self.r=r
        self.m=r+2
        self.s=s=2*r+1
        self.n=3*r+3
        self.a=a
        self.G=defaultdict(set)
    def H(self,k,i):return self.r+k,i+self.s*((self.a+k+i)%2)
    def V(self,k,x):return k+self.s*((self.a+self.r+k+x+1)%2),x
    def Z(self,b,k):return self.H(k,(self.r+1)*b)
    def U(self,k,x):
        assert (self.m+x+k)%2==self.a
        return self.r+k,self.m+x
    def X(self,b,k):return self.U(k,0 if b else self.r-2)
    def core(self,k,j):return self.H(k//2,1+j//2) if j%2 else self.V(k//2,self.r+1+j//2)
    def point(self,k,j):return self.core(2*k+1,2*j)
    def path(self,*w):
        for u,v in pairwise(w):
            assert {abs(u[k]-v[k]) for k in [0,1]}=={self.r,self.r+1},(u,v)
            assert v not in self.G[u],(u,v)
            self.G[u].add(v);self.G[v].add(u)
    def rail(self,b,start,end,drops=()):
        for k in range(start,end):
            if k not in drops:self.path(self.Z(b,k),self.V(k,self.r+self.m*b),self.Z(b,k+1))
    def toe(self,b,k,l,h=None):
        y=self.r+self.m*b
        if k!=l:y+=self.s*(1-2*b)
        if h is None:h=min(k,l)
        self.path(self.Z(b,k),self.V(h,y),self.X(b,l))
    def grid(self,A):
        for (y,x),(k,j) in pairwise(A):
            self.path(self.U(y,x),self.V(min(y,k),2+min(x,j)),self.U(k,j))
    def remove(self,w):
        for u,v in pairwise(w):
            self.G[u].remove(v);self.G[v].remove(u)
            if not self.G[u]:del self.G[u]
            if not self.G[v]:del self.G[v]
    def vertical(self,b,k):
        self.path(self.Z(b,k),self.V(k,self.r+self.m*b),self.Z(b,k+1))
    def replace(self,b,k):
        r=self.r
        a=self.Z(b,k);z=self.Z(b,k+1)
        p=self.H(k,1 if not b else r);q=self.H(k+1,1 if not b else r)
        v=self.point(k,r*b)
        self.remove([p,v,q])
        self.remove([a,self.V(k,r+b*self.m),z])
        for x,y in [(a,q),(z,p)]:
            h=v[1]+(self.s if not b and x[1]>=self.s else -self.s if b and x[1]<self.s else 0)
            self.path(x,self.V(k,h),y)
    def short(self,b,k):
        # Detour at a corner. k = 0 or r.
        r=self.r;h=min(k,r-1)
        self.path(self.Z(b,k),self.point(h,b*r),self.H(k,r if b else 1),
                  self.V(h,0 if b else self.n-1),self.Z(b,1 if not k else r-1))
    def frame(self,reserved,skip,ab):
        r=self.r
        path=[ab(i,j) for i,j in side(r)]
        def sel(q):
            i,j=q
            return (int(j>r),r if i>r else 0) if min(i,2*r-i)+min(j,2*r-j)==1 else (-1,-1)
        self.path(*(self.core(i,j) for i,j in path if sel((i,j)) not in skip))
        for b,k in reserved:
            self.remove([self.point(min(k,r-1),r*b),self.H(k,r if b else 1)])
            h=min(k,r-1)
            self.path(self.Z(b,k),self.point(h,b*r))
            self.path(self.H(k,r if b else 1),self.V(h,0 if b else self.n-1),
                      self.Z(b,1 if not k else r-1))
        for b,k in skip:self.short(b,k)
    def odd(self):
        r=self.r
        p=r%4==3
        if p:
            self.frame([],[(1,r)],lambda i,j:(j,i))
            self.path(self.point(0,0),self.Z(0,0))
        else:
            self.frame([(0,0)],[],lambda i,j:(i,2*r-j))
            self.path(self.point(r-1,r),self.Z(1,r))
            self.vertical(0,0)
        for k in range(0,r,2):
            self.grid([(k+1-j%2,j) for j in range(r-1)])
        if not p:self.toe(0,2,2,1)
        R=range(2 if p else 4,r-1,4)
        self.rail(0,0 if p else 2,r,R)
        for k in R:
            self.toe(0,k,k)
            self.toe(0,k+1,k+2)
        self.toe(0,r,r-1)
        self.toe(1,0,1)
        L=range(3,r,4)
        self.rail(1,0,r-1 if p else r,L)
        for k in L:
            self.toe(1,k,k)
            self.toe(1,k+1,k+2)
        if p:
            self.toe(1,r,r,r-1)
            for k in range(3,r,4):self.replace(0,k)
        return self.H(0,r),self.X(0,0)
    def even1(self):
        r=self.r
        self.frame([],[],lambda i,j:(i,j))
        self.path(self.point(r-1,0),self.Z(0,r))
        for b in range(2):self.rail(b,0,r)
        self.toe(0,0,1);self.toe(1,r,r-1)
        self.grid(opposite(r//2))
        return self.H(0,1),self.Z(1,0)
    def even0(self):
        r=self.r
        self.frame([(0,0),(1,0),(0,r)],[],lambda i,j:(i,2*r-j))
        self.path(self.point(r-1,r),self.Z(1,r))
        self.vertical(0,0)
        self.toe(1,0,0);self.toe(1,1,0)
        self.toe(1,2,2,1)
        self.rail(1,2,r,range(3,r,2))
        for k in range(4,r+1,2):
            self.toe(1,k-1,k);self.toe(1,k,k,k-1)
        self.grid([(0,r-2)]+[(i%2,i) for i in range(r-3,0,-1)]+[(2,0)])
        self.toe(0,2,2,1)
        self.grid([(2,r-2)]+[(y+2,x+1) for y,x in wrap(r-3)]+[(4,r-2)])
        if r==4:
            self.vertical(0,2)
            self.toe(0,4,4,3)
        else:
            self.toe(0,r,r,r-1);self.toe(0,r-1,r)
            self.rail(0,2,4)
            self.toe(0,4,4)
            self.replace(0,2)
            for k in range(6,r,2):
                self.toe(0,k-1,k);self.toe(0,k,k)
                self.vertical(0,k-1)
                self.replace(0,k-1)
        return self.H(0,r),self.X(0,0)
    def read(self,s,t):
        assert set(x for x in self.G if len(self.G[x])!=2)=={s,t},[(z,v) for z,v in self.G.items() if len(v)!=2][:5]
        w=[s]
        while w[-1]!=t:
            v,=self.G[w[-1]]-set(w[-2:-1])
            w.append(v)
            assert len(w)<=len(self.G)
        assert len(w)==len(self.G),('unjoined',len(w),len(self.G),list(set(self.G)-set(w))[:3])
        return w

def build(r,c=False):
    n=3*r+3
    A=Fan(r)
    if r%2:
        w=A.read(*A.odd())
        v=[(3*r-y,x) for y,x in w]
    else:
        w=[(3*r-y,n-1-x) for y,x in A.read(*A.even0())]
        C=Fan(r,1)
        v=C.read(*C.even1())
    return w+v if c else augment(r,n,w+v)
if __name__=='__main__':
    import literal,traceback
    for r in [3,4,5,6,7,8,9,10,11,12,14,15,17,18,19,20,27,37]:
        try:
            for c in [True,False]:
                w=build(r,c)
                l,t,S=literal.read(r,3*r+3,w,c)
                assert len(l)==2*(r+1)*(3*r+3)-1-c and len(t)==2
            print('ok',r)
        except Exception as e:print('failed',r,traceback.extract_tb(e.__traceback__)[-1].lineno,repr(e))
