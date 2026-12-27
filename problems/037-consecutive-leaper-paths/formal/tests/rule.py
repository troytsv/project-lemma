"""Test revised single layer only. Imported generators supply cap and interior."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from physical import rotate, extend, graph, tour, read, colour, maximal, ports
def short(r,E,mutate=False):
    h=E//2
    t=2*int(h>0 and h%3==0 and not mutate)
    l=E-t
    q,p=l//2,t//2
    def proposal(r,N,l,t):
        if not q:
            for i in range(r):
                yield 1,i,(i+r if i==l==0 else i+r+1)
        else:
            for i in range(1+p,r-q):
                yield 1,i,i+r+1
    return l,t,lambda a: rotate.links(r,2*r+2,a,l,t,offers=proposal)
def plan(r,n,mutate=False):
    E=n-4*r-4
    assert 0<=E<4*r
    if E<2*r:return short(r,E,mutate)
    l,t=extend.split(r,n)
    return l,t,lambda a:extend.both(r,2*r+2,a,l,t)
def trial(r,E,mut=False):
    n=4*r+4+E
    l,t,build=plan(r,n,mut)
    H=[]
    for a in (0,1):
        g=[tuple((y,x+l) for y,x in triple) for triple in build((a+l)%2)]
        H.extend(g)
        P=tour(graph(g))
        colour(r,n,P,a)
        assert 1 in ports(r,P,True,a)
    P=rotate.finish(r,n,0,H,True,cuts=(l,l+r+1,2*r+2))
    maximal(r,n,P,True)
    assert all(1 in ports(r,P,True,a) for a in (0,1))
    return l,t
if __name__=='__main__':
    tests={3:[0,1,2,3,4,5,6,7,9,11],4:[4,5,6,7,8,9,14,15],5:[6,7,9,10],6:[6,7,10,11],7:[8,12,13],8:[12,13,14,15],9:[17],10:[18,19,20,21,39],12:[6,12,18,23,24],13:[24,25,51]}
    for r,Es in tests.items():
        for e in Es:
            print(r,e,trial(r,e))
    for r,e in [(4,6),(6,7),(10,18)]:
        try:trial(r,e,True)
        except ValueError as err:
            assert err.args[0]=='disconnected'
            print('Mutant disconnected',r,e)
        else:raise AssertionError('accepted no rotation')
    print('PASS',sum(map(len,tests.values())))
