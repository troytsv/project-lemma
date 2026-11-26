"""Search genuine fifteen-block covers on bounded point-type pools."""
from collections import Counter
from pathlib import Path
from itertools import combinations
import time,json,sys
from ortools.sat.python import cp_model
HERE=Path(__file__).resolve().parent
def solve(core,excess,rank,seconds):
    model=cp_model.CpModel();types=[];xs=[];acts=[]
    for m in range(32768):
        r=m.bit_count()
        if not 4<=r<=rank:continue
        hits=[(m&t).bit_count() for t in core]
        cost=sum(hits)-len(core)
        if min(hits)==0 or max(hits)>3 or cost>excess:continue
        if 2*cost + (r-1)>12*r-40:continue
        max_count=min(12,(12*r-40-2*cost)//(r-1))
        x=model.new_int_var(0,max_count,"");a=model.new_bool_var("")
        model.add(x>=1).only_enforce_if(a);model.add(x==0).only_enforce_if(a.Not())
        types.append(m);xs.append(x);acts.append(a)
    model.add(sum(xs)==40-2*len(core))
    for i in range(15):model.add(sum(x for m,x in zip(types,xs) if m>>i&1)<=12-2*sum(t>>i&1 for t in core))
    for t in core:model.add(sum(((m&t).bit_count()-1)*x for m,x in zip(types,xs))<=2)
    for i,j in combinations(range(len(types)),2):
        if not types[i]&types[j]:model.add_bool_or([acts[i].Not(),acts[j].Not()])
    s=cp_model.CpSolver();s.parameters.num_search_workers=1;s.parameters.max_time_in_seconds=seconds
    status=s.solve(model);w=[]
    if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        w=core*2+[m for m,x in zip(types,xs) for _ in range(s.value(x))]
        assert len(w)==40 and all(a&b for a,b in combinations(w,2)) and all(sum(m>>i&1 for m in w)<=12 for i in range(15))
    return s.status_name(status),len(types),w
if __name__=="__main__":
    start=time.process_time();out=[];w=[]
    for cost in (1,2,3):
        for k in ("seven","six","five"):
            for i,core in enumerate(json.loads((HERE.parent/"enumeration"/(k+"_line_representatives.json")).read_bytes())):
                t=time.process_time();status,n,w=solve(core,cost,6,1.5)
                out.append(dict(k=k,index=i,cost=cost,n=n,status=status,seconds=time.process_time()-t))
                if w or time.process_time()-start>55:break
            if w or time.process_time()-start>55:break
        if w or time.process_time()-start>55:break
    (HERE/"construct.json").write_text(json.dumps(dict(runs=out,witness=w,cpu=time.process_time()-start),indent=1))
    print(len(out),Counter(r["status"] for r in out),len(w),time.process_time()-start)
