"""Check the example against a forbidden draw and the Lean literal."""
import runpy,re,sys
from pathlib import Path
from math import prod,comb
from fractions import Fraction as F
root=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("assertions required")
d=runpy.run_path(str(root/"assist/finite.py"))
mu,P,M,w=[d[s] for s in ("mu","P","M","witness")]
k,n=d["k"],d["n"]
x,y=0,2
def pair(product):
    return sum(w*abs(M[r,i][x]-M[r,j][y]) for i,j,w in product for r in range(k))/k
shared=pair([(i,i,t) for i,t in mu.items()])
independent=pair([(i,j,t*u) for i,t in mu.items() for j,u in mu.items()])
assert (shared,independent)==(0,F(2,27))
# In row zero, symbol zero has multiplier 4 and base 6. The field
# argument is 3. Omitting the multiplier yields 6 instead.
a,b=d["symbols"][x]
j=d["rows"][0][1]
assert (a,b,j,(j*b)%7)==(2,6,4,3)
assert d["keys"][0,(1,False)][x]==F(6,7)
assert d["key"]((1,False),a,b)==F(2,7)
assert d["ref"][a,3]!=d["ref"][a,6]
assert w[0]==((1,False),False)
counter=(((0,False),False),)+w[1:]
assert prod(mu.get(i,0)/2 for i,_ in w)==F(1,54)
assert prod(mu.get(i,0)/2 for i,_ in counter)==0
A=[P[r,wr] for r,wr in enumerate(w)]
assert A==[P[r,wr] for r,wr in enumerate(counter)]
for r,(i,bit) in enumerate(counter):
    assert d["respects"](d["keys"][r,i],A[r])
assert A[0][1]==A[1][1]
src=Path(sys.argv[1]).read_text(encoding="utf8")
def rows(start,end):
    body=src.split("def "+start+" ",1)[1].split(end,1)[0]
    return [list(map(int,v.split(","))) for v in re.findall(r"!\[([0-9,]+)\]",body)]
assert A==rows("position","def entry")
entries=rows("entry","theorem inverse_check")
assert entries==[[a.index(j) for j in range(n)] for a in A]
dist={}
for a in entries:
    for j in range(n):
        for h in range(j):
            u,v=sorted((a[j],a[h]))
            dist[u,v]=dist.get((u,v),0)+j-h
assert len(dist)==comb(n,2)
assert sum(abs(3*t-k*(n+1)) for t in dist.values())==3*d["best"]==264
assert F(2*comb(n,2),n**3)==F(n-1,n**2)
assert F(k*n*d["C"]**2,2*n**3)==F(k*d["C"]**2,2*n**2)
print("gap",x,y,shared,independent,"same permutations, weights 1/54 vs 0, 3I=264, column clash")
