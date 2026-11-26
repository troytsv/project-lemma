"""Construct the nine residual blocks after two doubled four-types intersect twice."""
import itertools,json,time,sys
from pathlib import Path
from ortools.sat.python import cp_model
here=Path(__file__).resolve().parent
base=[1,2,4|16,4|32,8|16,8|32]
rows=[7,56,448]
columns=[73,146,292]
def solve(t,plant_b,cap):
    sizes=[8,8,t,10-t,10-t,t]
    triples=[sum(1<<v for v in tr) for tr in itertools.combinations(range(9),3)]
    pools=[[m for m in triples if (g==0 or all(m&r for r in rows)) and
            (not plant_b or g==1 or all(m&c for c in columns))] for g in range(6)]
    model=cp_model.CpModel();xs=[];ons=[]
    for g,pool in enumerate(pools):
        counts={};active={}
        for m in pool:
            floor=int(g==0 and m in rows or plant_b and g==1 and m in columns)
            counts[m]=model.new_int_var(floor,min(sizes[g],12),"")
            active[m]=model.new_bool_var("")
            model.add(counts[m]==0).only_enforce_if(active[m].Not())
        model.add(sum(counts.values())==sizes[g])
        xs.append(counts);ons.append(active)
    for i in range(9):model.add(sum(x for group in xs for m,x in group.items() if m>>i&1)==12)
    for g,h in itertools.combinations(range(6),2):
        if base[g]&base[h]:continue
        for m,b in ons[g].items():
            for n,c in ons[h].items():
                if not m&n:model.add_bool_or([b.Not(),c.Not()])
    s=cp_model.CpSolver();s.parameters.num_search_workers=1;s.parameters.max_time_in_seconds=cap
    status=s.solve(model)
    result=[]
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        result=[15]*2+[51]*2
        result += [base[g]|m<<6 for g,group in enumerate(xs) for m,x in group.items() for _ in range(s.value(x))]
    return s.status_name(status),result
def main():
    start=time.process_time();runs=[];w=[]
    for both,cap in [(True,1.5),(False,3)]:
        for t in [5,4,3,2,1,0]:
            status,w=solve(t,both,cap);runs.append((t,both,status))
            if w:break
        if w:break
    data=dict(runs=runs,cpu_seconds=time.process_time()-start,memberships=w)
    (here/"doubled-run.json").write_text(json.dumps(data,indent=2))
    print(runs,data["cpu_seconds"],bool(w))
if __name__=="__main__":main()
