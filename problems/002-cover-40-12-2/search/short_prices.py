"""Find small integral coefficients for a human-readable tripartite certificate."""
from ortools.linear_solver import pywraplp
from pathlib import Path
import json,itertools,time
here=Path(__file__).resolve().parent
s=pywraplp.Solver.CreateSolver("SCIP")
s.SetNumThreads(1);s.SetTimeLimit(20000)
ps,pl,ss,sl,ls,cross,cl=[s.IntVar(0,100,"") for _ in range(7)]
os,ol=[s.IntVar(-100,100,"") for _ in range(2)]
M=s.IntVar(0,5000,"")
s.Add(ps-3*os-8*ss-20*sl<=0);s.Add(pl-2*ol-16*ls<=0)
s.Add(64*ps+60*pl+64*cross+320*cl>=9*M+1)
for a in range(9):
 for b in range(a+1):
    c=12-a-b
    if c<0:continue
    for u,v,z in itertools.product((0,1),repeat=3):
        i,j,k=(a*u if a<=6 else 0),(b*v if b<=6 else 0),(c*z if c<=7 else 0)
        s.Add(ps*(a+b)+pl*c+cross*a*b+cl*(a+b)*c+i*(os+ss*b+sl*c)+j*(os+ss*a+sl*c)+k*(ol+ls*(a+b))<=M)
s.Minimize(M);t=time.process_time();status=s.Solve()
if status in (s.OPTIMAL,s.FEASIBLE):
    out=dict(zip(("ps","pl","ss","sl","ls","cross","cl","os","ol","M"),[round(x.solution_value()) for x in (ps,pl,ss,sl,ls,cross,cl,os,ol,M)]))
    (here/"short-prices.json").write_text(json.dumps(out))
    print(out)
print("status",status,"cpu",time.process_time()-t)
