"""Construct 4r+3 through the one extra exterior column, in local integer
coordinates. Check movement and order only after translating physical squares."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from physical import read, maximal, colour, ports, rotate, graph, tour

def marks(r,a,miss=False,bad=False):
    # raw undirected edges (level,x) -- (layer,y)
    E=set()
    s=2*r+1
    def add(z,w):
        assert (z,w) not in E
        E.add((z,w))
    def segment(i,x,k,y,j,z):
        add((i,x),(k,y))
        add((j,z),(k,y))
    def cut(i,x,k,y,j,z):
        E.remove(((i,x),(k,y)))
        E.remove(((j,z),(k,y)))
    def decompose(i,x,k,y,j,m):
        E.remove(((i,x),(k,y)))
        segment(i,x,m,3*r+2+int(bad),j,2*s)
        add((j,2*s),(k,y))
    for b in (0,s):
        for x in range(s):
            for k in (r,-r):
                add(((1+b+x)%2,b+x),(0,b+(x+k)%s))
    E.remove((((1+r)%2,r),(0,2*r)))
    E.remove((((r+2)%2,s+r),(0,s)))
    add(((1+r)%2,r),(0,s))
    add(((r+2)%2,s+r),(0,2*r))
    for h in range(1,r):
        p=(1+h+1)%2 if a else (int(h<3)+h+1)%2
        for i in range(s):
            x=2*i+p
            z=2*((i+r)%s)+p
            segment(h+1,x,h,(x+z)//2,h+1,z)
        u,v,b,c=(0,1,r+1,r) if p else (s,2*r,3*r+1,3*r)
        cut(h,u,h-1,u+r,h,u+2*r)
        cut(h+1,v,h,v+r,h+1,v+2*r)
        segment(h,u,h,b,h+1,v)
        segment(h,u+2*r,h,c,h+1,v+2*r)
        if h==1 and not miss:decompose(1,s+1,0,3*r+2,1,1)
        if not p:decompose(h,s,h,3*r+1,h+1,h)
        if h==2 and a==0:
            E={((3-i,x),(2-k,y)) for (i,x),(k,y) in E}
    # mirror in columns, retaining colour and the outer contact on the left
    A={}
    for (i,x),(k,y) in E:
        aux=(k+s*((k+y+r+a+1)%2),2*s-y)
        A.setdefault(aux,[]).append((i+r,2*s-x))
    assert all(len(v)==2 for v in A.values())
    return [(u,g,v) for g,(u,v) in A.items()]
def test(r,mut=False):
    n=4*r+3
    T=[marks(r,a) for a in (0,1)]
    for a in range(2):
        P=tour(graph(T[a]))
        colour(r,n,P,a)
        assert 1 in ports(r,P,True,a)
    H=T[0]+T[1]
    W=rotate.finish(r,n,0,H,True,cuts=(2,r+3,2*r+2))
    maximal(r,n,W,True)
    assert all(1 in ports(r,W,True,a) for a in (0,1))
    for c in (0,n-r-2):
        Z=rotate.finish(r,n,0,H,False,join=((r,c),(2*r,c+r+1)))
        maximal(r,n,Z)
    if mut:
        for a in (0,1):
            Q=tour(graph(marks(r,a,miss=True)))
            read(r,n,Q,True)
            try:colour(r,n,Q,a)
            except AssertionError: pass
            else:raise AssertionError('missing insertion accepted')
            P=tour(graph(marks(r,a,bad=True)))
            try:read(r,n,P,True)
            except ValueError as z: assert z.args[0]=='move'
            else: raise AssertionError('moved auxiliary accepted')
    print(r,n,len(Z),len(W),'omission and false move rejected' if mut else 'checked')
if __name__=='__main__':
    for r in (3,4,5,6,7,8,10,13):test(r,r in (3,4))
