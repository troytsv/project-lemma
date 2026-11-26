"""Generate a replayable integer packing proof. Floating point only suggests rational cuts."""
import json,math,time,sys,itertools
from fractions import Fraction
from pathlib import Path
from collections import Counter
from ortools.linear_solver import pywraplp
from reservoir import permutations
from plane_frontier import solve,plane,white_representatives,add_constraint
HERE=Path(__file__).resolve().parent
FULL=8191

def certify_pack(types,lo,hi,deadline):
    if time.process_time()>deadline:raise TimeoutError
    remaining=[12-sum(l for m,l in zip(types,lo) if m>>i&1) for i in range(15)]
    if min(remaining)<0:return ["cap"]
    lp=pywraplp.Solver.CreateSolver("GLOP")
    x=[lp.NumVar(0,u-l,"") for l,u in zip(lo,hi)]
    constraints=[lp.Add(sum(v for m,v in zip(types,x) if m>>i&1)<=r) for i,r in enumerate(remaining)]
    lp.Maximize(sum(x))
    assert lp.Solve()==lp.OPTIMAL
    y=[Fraction(max(0,c.dual_value())).limit_denominator(10000) for c in constraints]
    denominator=math.lcm(*(q.denominator for q in y))
    prices=[int(q*denominator) for q in y]
    upper=denominator*sum(lo)+sum(a*b for a,b in zip(prices,remaining))
    for m,l,u in zip(types,lo,hi):
        reduced=denominator-sum(q for i,q in enumerate(prices) if m>>i&1)
        upper+=(u-l)*max(0,reduced)
    if upper<40*denominator:return ["dual",denominator,prices]
    vals=[l+v.solution_value() for l,v in zip(lo,x)]
    idx=max(range(len(vals)),key=lambda j:abs(vals[j]-round(vals[j])))
    lower=math.floor(vals[idx])
    if not lo[idx]<=lower<hi[idx] or abs(vals[idx]-round(vals[idx]))<1e-7:
        raise ValueError("no checked separating dual or available fractional branch")
    up=hi.copy();up[idx]=lower
    low=lo.copy();low[idx]=lower+1
    return ["integer",idx,lower,certify_pack(types,lo,up,deadline),certify_pack(types,low,hi,deadline)]

def prove(W,U,V,D,deadline):
    if time.process_time()>deadline:raise TimeoutError
    status,pop=solve(W,U,V,D,deadline)
    if not pop:
        types=[*W,*[m|8192 for m in U],*[m|16384 for m in V],*[m|24576 for m in D]]
        proof=certify_pack(types,[int(m in W) for m in types],[2 if m in W else 12 for m in types],deadline)
        return ["packing",proof]
    freq=Counter(pop)
    conflicts=[(m,n) for m,n in itertools.combinations(freq,2) if not m&n]
    assert conflicts
    m,n=max(conflicts,key=lambda pair:freq[pair[0]]*freq[pair[1]])
    if m&16384:m,n=n,m
    cut=m&FULL
    return ["separate",cut,prove(W,U,add_constraint(V,cut),D,deadline),
            prove(W,add_constraint(U,FULL^cut),V,D,deadline)]

def main():
    start=time.process_time();deadline=start+float(sys.argv[1])
    lines=[sum(1<<i for i in row) for row in plane()]
    cases={}
    for w in white_representatives(lines):
        W=[m for i,m in enumerate(lines) if w>>i&1]
        D=[0]
        for m in W:D=add_constraint(D,m)
        cases[w]=prove(W,D,D,D,deadline)
    line_maps=permutations(lines)
    point_maps=[]
    for g in line_maps:
        mapped=[]
        for i in range(13):
            intersection=FULL
            for j,m in enumerate(lines):
                if m>>i&1:intersection &= lines[g[j]]
            assert intersection.bit_count()==1
            mapped.append(intersection.bit_length()-1)
        point_maps.append(mapped)
    output=dict(lines=lines,point_permutations=point_maps,cases=cases,cpu_seconds=time.process_time()-start)
    (HERE/"plane-certificate.json").write_text(json.dumps(output,separators=(",",":")))
    print(len(cases),output["cpu_seconds"],"certified subtrees")
if __name__=="__main__":main()
