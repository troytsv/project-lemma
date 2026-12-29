"""Sensitivity with one rule change only, using whole prior boards and visited pegs."""
from pathlib import Path
from collections import Counter
import sys
import json

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import generate
import replay


def vectors(n):
    start=((0,)*n,-1,0)
    g={}
    todo=[start]
    for s in todo:
        if s in g:
            continue
        _,last,_=s
        g[s]={a:(q,d,1<<a[2] if last>=0 and d!=last else mask)
              for a,(q,d,mask) in generate.play(*s).items()}
        todo.extend(g[s].values())
    return start,g


def key(s):
    b,last,hist=s
    where={x:p for p,stack in enumerate(b) for x in stack}
    p=tuple(where[i] for i in range(1,len(where)+1))
    if not last:
        return p,-1,0
    indices=[next(i for i,h in enumerate(z) if last in h) for z in hist+(b,)]
    assert len(indices)==len(set(indices))
    return p,last-1,sum(1<<j for j in indices)


def stacks(n):
    g={}
    todo=[replay.opening(n)]
    seen=set()
    for s in todo:
        if s in seen:
            continue
        seen.add(s)
        nxt=[]
        for b,d,h in replay.moves(s).values():
            # A change after the opening drops only the pre-switch board.
            if s[1] and s[1]!=d:
                h=()
            t=b,d,h
            todo.append(t)
            nxt.append(key(t))
        u=key(s)
        assert u not in g or set(nxt)==set(g[u])
        g[u]=nxt
    return g


def lines(u,g,labels):
    v,r=labels[u]
    if not g[u]:
        assert v=='L' and r==0
        return [[]]
    edges=g[u]
    if v=='W':
        a=next(a for a,k in edges.items() if labels[k]==('L',r-1))
        edges={a:edges[a]}
    return [[str(min(i,j)+1)+str(max(i,j)+1)]+p
            for (d,i,j),t in edges.items() for p in lines(t,g,labels)]


def verify(n):
    root,g=vectors(n)
    expected=generate.outcome(g)
    alt=stacks(n)
    assert {u:set(x) for u,x in alt.items()}=={u:set(x.values()) for u,x in g.items()}
    labels=replay.attractor(alt)
    assert labels==expected
    replay.check_labels(alt,labels)
    assert labels[root]==('L',6)
    assert replay.attractor(replay.physical(n))[generate.encode(root)]==('D',None)
    tree=sorted(' '.join(p) for p in lines(root,g,labels))
    s=next(k for (d,i,j),k in g[root].items() if j==1)
    t=g[s][(1,0,2)]
    assert set(g[t])=={(0,1,2),(1,2,0)}
    assert (1,2,0) not in generate.play(t[0],1,5)
    return dict(disks=n,states=len(g),edges=sum(map(len,alt.values())),trees=tree,
                outcome='second',limit=6,tally=dict(Counter(x[0] for x in labels.values())))


if __name__=='__main__':
    if not __debug__:
        raise ValueError('assertions required')
    info=[verify(n) for n in (5,6)]
    print(info)
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('xb') as f:
            f.write((json.dumps(info,indent=2)+'\n').encode())
    else:
        assert info==json.loads((HERE/'switch-test.json').read_bytes())
