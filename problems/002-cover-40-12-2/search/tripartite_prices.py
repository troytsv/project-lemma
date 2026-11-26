"""Dual prices for the complete tripartite obstruction, using exact bounds in its verifier."""
from ortools.linear_solver import pywraplp
from fractions import Fraction
from pathlib import Path
import itertools,math,json,time
here=Path(__file__).resolve().parent
size=(8,8,20);rank=(3,3,2)
start=time.process_time()
rows=[(a,b,12-a-b) for a in range(9) for b in range(9) if 0<=12-a-b<=20]
s=pywraplp.Solver.CreateSolver("GLOP")
n=[s.NumVar(0,s.infinity(),"") for _ in rows]
l=[s.NumVar(0,q,"") for q in size];cons={}
s.Minimize(sum(n))
for g in range(3):
    marks=[]
    for j,p in enumerate(rows):
        if p[g] and 12-p[g]+11*(rank[g]-1)>=36-size[g]:
            y=s.NumVar(0,s.infinity(),"");s.Add(y<=p[g]*n[j]);marks.append((y,p))
    cons[f"occ{g}"]=s.Add(sum(y for y,p in marks)==rank[g]*l[g])
    cons[f"rep{g}"]=s.Add(sum(p[g]*v for v,p in zip(n,rows))+l[g]>=(rank[g]+1)*size[g])
    for h in range(3):
        if h==g:continue
        cons[f"mark{g}{h}"]=s.Add(sum(y*p[h] for y,p in marks)>=size[h]*l[g])
        if h>g:cons[f"cross{g}{h}"]=s.Add(sum(v*p[g]*p[h] for v,p in zip(n,rows))>=size[g]*size[h])
assert s.Solve()==s.OPTIMAL
rat={k:Fraction(c.dual_value()).limit_denominator(100000) for k,c in cons.items()}
# Symmetrize under swapping the two size-eight groups.
def swap(k):
    name=k.rstrip("012");digits=k[len(name):].translate(str.maketrans("01","10"))
    return name+("".join(sorted(digits)) if name=="cross" else digits)
rat={k:(f+rat[swap(k)])/2 for k,f in rat.items()}
d=math.lcm(*(f.denominator for f in rat.values()))
proof={k:int(f*d) for k,f in rat.items()}
result=dict(scale=d,price=proof,cpu_seconds=time.process_time()-start)
(here/"tripartite-certificate.json").write_text(json.dumps(result,indent=2))
print(result)
