"""Reachable Hanoi states for the bounded diagnostic; no game libraries or solver."""
from collections import Counter
from pathlib import Path
from time import process_time,perf_counter
import json
import sys

# A state stores each disk's peg, the last disk, and all pegs visited in its run.
# Indices start at zero inside the search. No prior move is represented by -1.
def play(p,last,used):
    if last>=0 and len(set(p))==1: return {}
    n=len(p)
    top=[p.index(i) if i in p else n for i in range(3)]
    out={}
    compulsory={}
    for a,k in enumerate(top):
        for b,t in enumerate(top):
            if k>=t:continue
            if k==last and used&(1<<b):continue
            q=p[:k]+(b,)+p[k+1:]
            visit=(used if k==last else 1<<a)|(1<<b)
            key=(k,a,b)
            out[key]=(q,k,visit)
            if k+1==t and t!=n:compulsory[key]=out[key]
    assert out
    return compulsory or out


def graph(n):
    s=((0,)*n,-1,0)
    G={}
    todo=[s]
    for p in todo:
        if p in G:continue
        G[p]=play(*p)
        todo.extend(G[p].values())
    return s,G


def outcome(G):
    res={s:('L',0) for s,v in G.items() if not v}
    back={s:[] for s in G}
    rem={s:len(v) for s,v in G.items()}
    todo=list(res)
    for s,m in G.items():
        for v in m.values():back[v].append(s)
    for s in todo:
        r,d=res[s]
        for b in back[s]:
            if b in res:continue
            rem[b]-=1
            if r=='L' or rem[b]==0:
                res[b]=('W' if r=='L' else 'L',d+1)
                todo.append(b)
    return {s:res.get(s,('D',None)) for s in G}


def encode(s):
    p,k,h=s
    return ''.join(str(x+1) for x in p)+'/'+str(k+1)+'/'+str(h)


def build():
    evidence={}
    for n in range(1,7):
        s,g=graph(n)
        value=outcome(g)
        print(n,len(g),sum(len(v) for v in g.values()),value[s],
              Counter(v for v,d in value.values()))
        if n<=5:
            evidence[str(n)]={encode(x):[*value[x],sorted(encode(z) for z in edges.values())]
                              for x,edges in g.items()}
    return (json.dumps(evidence,separators=(',',':'),sort_keys=True)+'\n').encode()


if __name__=='__main__':
    if not __debug__:
        raise ValueError('assertions required')
    start,wall=process_time(),perf_counter()
    data=build()
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('xb') as f:
            f.write(data)
    else:
        assert data==Path(__file__).with_name('states.json').read_bytes()
    print('certificate bytes',len(data),'CPU seconds',round(process_time()-start,4),'wall',round(perf_counter()-wall,4))
