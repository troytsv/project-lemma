"""Exhaust arbitrary point types meeting the two reserve blocks, for plane-line exteriors."""
import itertools,json,time,sys
from pathlib import Path
from collections import Counter
from ortools.sat.python import cp_model
from reservoir import plane, white_representatives
from complete import add_constraint
HERE=Path(__file__).resolve().parent
FULL=8191

def solve(W,U,V,D,deadline):
    model=cp_model.CpModel()
    types=[*W,*[m|8192 for m in U],*[m|16384 for m in V],*[m|24576 for m in D]]
    weights=[model.new_int_var(1,(12*m.bit_count()-40)//(m.bit_count()-1),"") if m in W else model.new_int_var(0,12,"") for m in types]
    model.add(sum(weights)==40)
    for i in range(15):model.add(sum(x for m,x in zip(types,weights) if m>>i&1)<=12)
    s=cp_model.CpSolver();s.parameters.num_search_workers=1
    s.parameters.max_time_in_seconds=max(.02,min(3,deadline-time.process_time()))
    status=s.solve(model)
    if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):return s.status_name(status),[]
    return "feasible",[m for m,x in zip(types,weights) for _ in range(s.value(x))]

def run(seed,wmask,deadline):
    W=[m for i,m in enumerate(seed) if wmask>>i&1]
    D=[0]
    for m in W:D=add_constraint(D,m)
    stack=[(D,D)]; nodes=Counter();pop=[]
    while stack and time.process_time()<deadline:
        U,V=stack.pop()
        status,pop=solve(W,U,V,D,deadline);nodes[status]+=1
        if not pop:continue
        freq=Counter(pop)
        conflicts=[(m,n) for m,n in itertools.combinations(freq,2) if not m&n]
        if not conflicts:break
        m,n=max(conflicts,key=lambda ab:freq[ab[0]]*freq[ab[1]])
        if m&16384:m,n=n,m
        assert m&8192 and n&16384
        A=m&FULL
        stack.extend([(U,add_constraint(V,A)),(add_constraint(U,FULL^A),V)])
        pop=[]
    verdict="witness" if pop else ("unfinished" if stack or nodes["UNKNOWN"] else "excluded_by_solver")
    return dict(mask=wmask,nodes=nodes,left=len(stack),verdict=verdict,memberships=pop)

def main():
    start=time.process_time();budget=float(sys.argv[1])
    lines=[sum(1<<i for i in row) for row in plane()]
    runs=[]
    for w in white_representatives(lines):
        if time.process_time()-start>=budget:break
        runs.append(run(lines,w,min(start+budget,time.process_time()+12)))
        if runs[-1]["memberships"]:break
    data=dict(runs=runs,cpu_seconds=time.process_time()-start)
    (HERE/"plane-frontier-run.json").write_text(json.dumps(data,indent=2))
    print([(r["verdict"],sum(r["nodes"].values())) for r in runs],data["cpu_seconds"])
if __name__=="__main__":main()
