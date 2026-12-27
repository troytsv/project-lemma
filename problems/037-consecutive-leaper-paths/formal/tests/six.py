"""Recover the six optional extra visits from the literal numbered boards."""
import sys
from pathlib import Path
from hashlib import sha256
from itertools import pairwise

def exhibits():
    data = Path(sys.argv[1])/'exhibits.txt'
    assert sha256(data.read_bytes()).hexdigest()=='b477a8174b09537c279a5c067c188b34d818f0b84edde11c79708b021a66cea0'
    lines=iter(data.read_text('utf8').splitlines())
    for r in (3,4,5,6,8,10):
        h=3*r+1
        n=h+2
        m=2*(r+1)*n
        assert list(map(int,next(lines).split()))==[r,n,0,m]
        matrix=[next(lines).split() for _ in range(h)]
        assert all(len(row)==n for row in matrix)
        index=[m if x=='.' else int(x)-1 for line in matrix for x in line]
        assert sorted(x for x in index if x!=m)==list(range(m))
        P=[divmod(index.index(i),n) for i in range(m)]
        assert len(set(P))==m
        assert all({abs(x-z),abs(y-w)}=={r,r+1} for (x,y),(z,w) in pairwise(P))
        mid=lambda z:r<=z[0]<=2*r
        U,V=[(u,v) for u,v in pairwise(P) if mid(u) and mid(v)][0]
        assert sum(mid(u) and mid(v) for u,v in pairwise(P))==1
        if r%2==0:assert any(p[1]%2 and (p[1]<=r or p[1]>=2*r+2) for p in (U,V))
        yield r,n,P
    assert not ''.join(lines).strip()

def pack(a):
    assert all(0<=z<4096 for z in a)
    p=sum(z<<(12*i) for i,z in enumerate(a))
    assert [p//(4096**i)%4096 for i in range(len(a))]==a
    return hex(p)

def lean(r,n,P,c=False):
    h=3*r+1
    m=len(P)
    path=[i*n+j for i,j in P]
    index=[m]*(h*n)
    for z,t in enumerate(path):index[t]=z
    assert all(index[t]==z for z,t in enumerate(path))
    kind='ClosedAt' if c else 'OpenAt'
    call='cycle (by decide)' if c else 'openPath'
    return f"""def witness : WalkCode where
  seq := {pack(path)}
  index := {pack(index)}

set_option maxRecDepth 4096 in
theorem attained : {kind} {r} {h} {n} {m} := by
  apply witness.{call} (by decide)
  decide +kernel
"""

def emit(title,r,n,P):
    code=f"""module

public import WalkCode

@[expose] public section
namespace Thin.{title}

{lean(r,n,P)}
end Thin.{title}
"""
    f=Path(__file__).resolve().parent.parent/'formal'/(title+'.lean')
    raw=code.encode('utf8')
    assert f.read_bytes()==raw
    print(title,r,n,len(P),sha256(raw).hexdigest())

if __name__=='__main__':
    for r,n,P in exhibits():
        emit('Bonus'+str(r),r,n,P)
