"""Replay the manuscript's concrete move tables with literal stacks and whole boards."""
from pathlib import Path
from itertools import permutations
import sys
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import replay as r
from region import kept,children,id_of

if not __debug__: raise RuntimeError("assertions required")

def reflect(line):
    return [''.join(sorted(e.translate(str.maketrans('23','32')))) for e in line]

def tree(n,lines,altered=False):
    lines=[x.split() for x in lines]
    lines+=list(map(reflect,lines))
    visited={}
    def walk(s,paths,prefix):
        visited[' '.join(prefix)]=s if altered else r.encode(s)
        if r.terminal(s):
            assert paths==[[]] and len(prefix)%2==0
            return
        assert all(paths)
        choices=r.moves(s)
        used={line[0] for line in paths}
        if len(prefix)%2:
            assert len(used)==1
        else:
            assert used==choices.keys(),(n,prefix,used,choices.keys())
        for m in sorted(used):
            b,d,h=choices[m]
            if altered and s[1] and s[1]!=d: h=()
            walk((b,d,h),[line[1:] for line in paths if line[0]==m],prefix+[m])
    walk(r.opening(n),lines,[])
    print(n,'altered' if altered else 'main',len(lines),'complete lines with all first-player choices')
    return visited

tree(2,['13 23 13 23'])
tree(2,['13 23 13 23'],True)
left='12 23 12 23 13 12 23 13'
right='12 23 12 23 12 23 13 23 13 12'
three=tree(3,[left,right])
for prefix,board in [('12 23 12 23','221'),(left[:-6],'123'),(left[:-3],'133'),
                     (right[:-12],'131'),(right[:-6],'231')]:
    assert three[prefix].split('/')[0]==board
r.printed_example()
for n in [3,4,5,6]:
    alt=tree(n,['12 13 13 12','12 13 23 23 13 12'],True)
    assert alt['12 13'][1:]==(2,()) and set(r.moves(alt['12 13']))=={'13','23'}
    s=r.moves(r.moves(r.opening(n))['12'])['13']
    assert r.encode(s).endswith('/2/5') and set(r.moves(s))=={'23'}

def reject(check):
    try: check()
    except (AssertionError,KeyError): return
    raise RuntimeError('bad example accepted')

reject(lambda: tree(3,[left[:-2]+'12',right]))
reject(lambda: tree(3,[left]))
reject(lambda: tree(5,['12 13 13 12','12 13 23 23 13 12']))

# Verify the physical return diagram on a six-disk board. Prior move was not disk 5.
before=((4,3,2,1),(6,),(5,))
# Use the exact histories found by legal traversal rather than assuming a marker.
pending=[r.opening(6)]
seen=set()
arrivals=set()
for s in pending:
    if s in seen: continue
    seen.add(s)
    for edge,t in r.moves(s).items():
        if s[0]==before and t[0]==((4,3,2,1),(6,5),()):
            assert edge=='23' and s[1]!=5 and t[2]==(before,)
            arrivals.add(r.encode(t))
        pending.append(t)
assert arrivals=={'111122/5/6'}
assert {str(a)*4+str(b)+'/5/'+str(7-(1<<(a-1))) for a,b,c in permutations((1,2,3))}==set(r.load('audit.json')['arrivals'])
after=((4,3,2,1),(5,),()),5,(((4,3,2,1),(),(5,)),)
assert r.encode(after)=='11112/5/6'
def row(i,b,indices):
    key=(r.encode(after),b)
    assert kept[i]==key
    targets=[(r.encode(t),1-b) for t in r.moves(after).values()]
    assert sorted(children[key])==sorted(targets)
    expected=[id_of[k] for k in targets if k in id_of]
    assert expected==indices
    assert len(indices)==(1 if b else len(targets))
    for j,t in zip(indices,targets):
        assert kept[j]==t
row(7,0,[151,296])
row(8,1,[150])
reject(lambda:row(7,0,[296,151]))
reject(lambda:row(8,1,[151]))
print('checks passed for the physical return, six arrivals, role rows and five negative controls')
