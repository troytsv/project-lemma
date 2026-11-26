"""Necessary constraints on residual block counts with the minimum-rank points marked."""
import itertools,json,time
from pathlib import Path
from ortools.linear_solver import pywraplp
HERE=Path(__file__).resolve().parent
def compositions(total,caps):
    if len(caps)==1:
        if total<=caps[0]:yield (total,)
        return
    for n in range(min(caps[0],total)+1):
        for rest in compositions(total-n,caps[1:]):yield (n,)+rest
def solve(t):
    sz=(8,8,t,10-t,10-t,t);cross=((1,2,3,4,5),(0,2,3,4,5),(0,1,5),(0,1,4),(0,1,3),(0,1,2))
    rows=list(compositions(12,sz))
    s=pywraplp.Solver.CreateSolver("GLOP")
    count=[s.NumVar(0,9,"") for p in rows];s.Minimize(sum(count))
    marked=[s.NumVar(0,4 if g<2 else sz[g],"") for g in range(6)]
    s.Add(sum(marked[2:])>=8)
    for g,others in enumerate(cross):
        rank=3 if g<2 else 2;needed=sum(sz[h] for h in others)
        occ=[]; indices=[]
        for i,p in enumerate(rows):
            if not p[g] or sum(p[h] for h in others)+11*(rank-1)<needed:continue
            y=s.NumVar(0,s.infinity(),"")
            s.Add(y<=p[g]*count[i]);occ.append(y);indices.append(i)
        s.Add(sum(occ)==rank*marked[g])
        s.Add(sum(p[g]*x for p,x in zip(rows,count))>=(rank+1)*sz[g]-marked[g])
        for h in others:
            s.Add(sum(y*rows[i][h] for i,y in zip(indices,occ))>=sz[h]*marked[g])
            if h>g:s.Add(sum(x*p[g]*p[h] for x,p in zip(count,rows))>=sz[g]*sz[h])
    status=s.Solve()
    return dict(t=t,patterns=len(rows),status=status,objective=s.Objective().Value(),marked=[a.solution_value() for a in marked])
if __name__=="__main__":
    start=time.process_time()
    result=[solve(t) for t in [4,5]]
    print(result)
    (HERE/"marked-rows-run.json").write_text(json.dumps(dict(cases=result,cpu_seconds=time.process_time()-start),indent=2))
