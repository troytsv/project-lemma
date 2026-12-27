"""Check the window premises on both sources and final boards."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from physical import attach, rotate, tour, graph, colour, ports, maximal, read, reject
tests=[(3,14),(3,15),(3,16),(3,17),(3,20),(3,21),(3,27),
       (4,19),(4,20),(4,21),(4,26),(4,27),(4,35),
       (6,36),(7,43),(8,52),(8,60),(9,75)]
for r,n in tests:
    assert 4*r+2<=n<8*r+4
    T,K,C=attach.core(r,n)
    P=attach.attach(r,n,closed=True)
    maximal(r,n,P,True)
    for a in (0,1):
        Q=tour(graph(T[a]))
        colour(r,n,Q,a)
        assert K[a] in ports(r,Q,True,a)
        assert K[a] in ports(r,P,True,a)
    print(r,n,K)
for r in (3,4):
    n=4*r+4
    for a in (0,1):
        raw=tour(graph(rotate.links(r,2*r+2,a,0,0)))
        read(r,n,raw,True)
        new=tour(graph(attach.core(r,n)[0][a]))
        first,second=[set(ports(r,P,True,a)) for P in (raw,new)]
        print('unmodified vs modified',r,a,sorted(first),sorted(second))
        assert 1 not in first and 1 in second
bad=attach.attach(4,19,True)
bad[3]=bad[4]
reject('repeat',lambda:read(4,19,bad,True))
print('PASS',len(tests),'boards, 2 families plus closed contacts each. Repeated visit rejected.')
