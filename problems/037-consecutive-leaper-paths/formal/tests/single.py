"""One-sided short rule. Only switch zero responds to the period three test."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from physical import rotate
from physical import ports,tour,graph,colour,maximal
def make(r,l,bad=False):
    assert 0<=l<=2*r-1
    def offer(r,n,l,t):
        assert t==0
        if (l//2%3!=2)^bad:
            yield 1,0,r+(l>0)
        for i in range(1,r-l//2):
            yield 1,i,i+r+1
    return [(lambda T:[tuple((y,x+l) for y,x in U) for U in T])(
        rotate.links(r,2*r+2,(a+l)%2,l,0,offers=offer)) for a in (0,1)]
def check(r,l,bad=False):
    n=4*r+4+l
    G=make(r,l,bad)
    for a in range(2):
        P=tour(graph(G[a]))
        colour(r,n,P,a)
        assert 1 in ports(r,P,True,a)
    x=l+l%2
    W=rotate.finish(r,n,0,G[0]+G[1],True,cuts=(x,x+r+1,2*r+2))
    maximal(r,n,W,True)
    assert all(1 in ports(r,W,True,a) for a in [0,1])
if __name__=='__main__':
    for r,L in [(3,[0,1,2,3,4,5]),(4,[4,6,7]),(6,[5,7,10,11]),(7,[12,13]),(13,[24,25])]:
        for l in L:
            check(r,l)
            print("verified",r,l)
    for r,l in [(3,1),(3,4),(4,6),(6,11),(13,25)]:
        try:check(r,l,True)
        except ValueError as e:assert e.args[0]=='disconnected'
        else:raise AssertionError((r,l))
    print("PASS and opposite choice disconnects five controls")
