"""Drop every cross requirement between points meeting either reserve block."""
import json,time
from collections import Counter
from ortools.sat.python import cp_model
from pathlib import Path
from reservoir import plane,white_representatives
from complete import add_constraint
here=Path(__file__).resolve().parent
def main():
    start=time.process_time()
    lines=[sum(1<<i for i in t) for t in plane()]
    runs=[]
    for w in white_representatives(lines):
        W=[m for i,m in enumerate(lines) if w>>i&1]
        T=[0]
        for m in W:T=add_constraint(T,m)
        model=cp_model.CpModel()
        white=[model.new_int_var(1,2,"") for _ in W]
        inside=[model.new_int_var(0,12,"") for _ in T]
        model.add(sum(white)>=16);model.add(sum(inside)<=24)
        for i in range(13):model.add(sum(t for m,t in zip(W+T,white+inside) if m>>i&1)<=12)
        model.maximize(sum(white+inside))
        s=cp_model.CpSolver();s.parameters.num_search_workers=1
        s.parameters.max_time_in_seconds=8
        status=s.solve(model)
        runs.append(dict(white=w,count=len(W),transversals=len(T),status=s.status_name(status),upper=s.best_objective_bound,found=s.objective_value))
    r=dict(runs=runs,cpu_seconds=time.process_time()-start)
    (here/"white-run.json").write_text(json.dumps(r,indent=2))
    print([(t['count'],t['found'],t['upper']) for t in runs],r['cpu_seconds'])
if __name__=='__main__':main()
