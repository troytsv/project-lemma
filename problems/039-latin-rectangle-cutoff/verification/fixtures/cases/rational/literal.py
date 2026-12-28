"""Direct label, displayed-array and arithmetic tests. No Lean witness generator."""
from pathlib import Path
from itertools import combinations,product
from fractions import Fraction as F
from math import gcd,comb,floor,ceil,prod
from hashlib import sha256
import sys,re
if not __debug__:raise RuntimeError("enable assertions")
ROOT=Path(__file__).resolve().parent
# Project Lemma 036 at commit 360d8c45718dcd967f3fac0f3852742e07dea4bc.
# Statement.lean SHA-256 95f0ba5de7b779586155939b4186571143553159da1298c4b2c83a8ce636710b.
# Only the minimizer definition is required. This checks the excerpt offline.
TAG='latin-rectangle-heights-v1.0.0'
def published():
    spec=Path(sys.argv[1]).read_bytes()
    assert sha256(spec).hexdigest()=='52f0f46cafdd6ec1e5d74eba961c7d5d3112663eda0fb55818417811eacf7065'
    statement=(ROOT/'minimizer.txt').read_text(encoding='utf8')
    part=statement.split('def claim_limit_minimizer : Prop :=')[1].split('/--')[0]
    expected='''(((∑ u : Fin n, ∑ v : Fin n, if u < v then |(∑ i : Fin k,
        |((B.pos i u).val:ℚ) - (B.pos i v).val|) - k*((n:ℚ)+1)/3| else 0):ℚ):ℝ)/(n:ℝ)^3'''
    norm=lambda s:re.sub(r'\s','',s)
    assert norm(expected) in norm(part)
    assert norm(expected.replace('u < v','u ≠ v')) not in norm(part)
    print('PASS score excerpt and rectangle definition',TAG,sha256(statement.encode()).hexdigest())
def score(rows):
    n=len(rows[0]); k=len(rows)
    assert all(sorted(a)==list(range(n)) for a in rows)
    assert all(len(set(t))==k for t in zip(*rows))
    # Each cut separating the pair contributes one to the distance.
    ds=[sum((x in row[:i])!=(y in row[:i]) for row in rows for i in range(1,n))
        for x,y in combinations(range(n),2)]
    center=F(k*(n+1),3)
    total=sum(abs(d-center) for d in ds)
    # Independently invert displayed rows and include just the strict upper triangle.
    pos=[[a.index(i) for i in range(n)] for a in rows]
    direct=sum(abs(sum(abs(a[x]-a[y]) for a in pos)-center)
        for x,y in product(range(n),repeat=2) if x<y)
    assert total==direct
    return pos,ds,total/n**3
def scores():
    a=score([[0,1,2],[1,2,0]])
    assert a[2]==F(4,81) and 2*a[2]==F(8,81)
    wrong=[[1,0,2,3],[0,2,3,1]]
    b,d,t=score(wrong)
    assert d==[4,2,4,4,4,2] and t==F(1,12)
    assert score(b)[2]==F(1,24)
    try:score([[0,1,2],[0,2,1]])
    except AssertionError:pass
    else:raise AssertionError('column collision accepted')
    print('PASS displayed rows, 4/81 vs 8/81, 1/12 vs 1/24, reject repeated column')
def sign(V):
    return ((-V[0])%6,(-V[1])%6)
def cost(S,z,tau):
    assert all(tau(a) in S and tau(tau(a))==a and z(tau(a))==sign(z(a)) for a in S)
    pairs=sum(a!=b and z(a)==z(b) for a,b in product(S,repeat=2))
    drift=sum((z(a)==z(b))+(z(a)==sign(z(b)))-(a==b)-(a==tau(b)) for a,b in product(S,repeat=2))
    return pairs,drift,F(24*pairs,3*len(S)**2)
def phases():
    all6=set(product(range(6),repeat=2))
    rows={a for a in all6 if gcd(6,*a)==1}
    transversal={1,2}
    assert len(rows)==24 and all((a in transversal)!=((-a)%5 in transversal) for a in range(1,5))
    assert not all((a in {1,4})!=((-a)%5 in {1,4}) for a in range(1,5))
    for S,n,num,den in [(all6,72,2,3),(all6-{(0,0)},70,24,35)]:
        A=set(product(rows,transversal))
        E=set(product(S,transversal))
        assert (len(A),len(E))==(48,n) and F(len(A),len(E))==F(num,den)
        assert cost(S,lambda a:a,sign)==(0,0,0)
        assert cost(S,lambda a:(0,3) if a==(3,0) else a,sign)==(2,4,F(16,len(S)**2))
    wrong=all6-{(1,0)}
    assert len(wrong)==35 and sign((5,0)) not in wrong and (5,0) in wrong
    copies={(0,x) for x in all6}|{(1,(0,0))}
    assert cost(copies,lambda a:a[1],lambda a:(a[0],sign(a[1])))==(2,4,F(16,1369))
    print('PASS literal rows 48, 72/70 symbols, zero cost, fixed-size collisions, lost mate, copy charge')
def ratios():
    for m,u,v in [(60,2,3),(240,4,6),(576,24,35)]:
        assert m%(u*u)==0
        B=sum(gcd(i,j,m)==1 for i,j in product(range(m),repeat=2))
        C,r=divmod(B*v,u)
        assert r==0 and B<C<m*m and B==m*m*prod(1-F(1,d*d) for d in (2,3,5) if m%d==0)
        for p in (5,7,11,13,101):
            n=C*((p-1)//2)
            k=B*((p-1)//2)
            assert (p-1)//2<=k<n and k*v==n*u
            assert floor(F(u*n,v))==ceil(F(u*n,v))==k
            assert floor(F(u*(n+1),v))<ceil(F(u*(n+1),v))
    assert all(24*v!=C*v for v in (1,2) for C in range(25,37))
    print('PASS proper C counts at m=60,240,576, including 4/6 and both roundings. Width +1 separates them')
def early():
    k,n=16,18
    assert 9*k==8*n
    center=F(k*(n+1),3)
    gap=min(center-floor(center),ceil(center)-center)
    assert gap==F(1,3) and gap*comb(n,2)==51 and F(51,n**3)>F(1,200)
    assert F(24*28,3)==224
    witness=[[(i+x)%n for x in range(n)] for i in range(k)]
    assert score(witness)[2]>=F(51,n**3)
    print('PASS 8/9 p=5: actual Latin neighbor, floor 51/5832 > 1/200, p=7 integer center only')
if __name__=='__main__':
    published()
    scores()
    phases()
    ratios()
    early()
