"""Optimize capacity-12 coverings whose incidence types project onto lines of PG(2,3)."""
import itertools,json,time
from pathlib import Path
from ortools.sat.python import cp_model
here=Path(__file__).resolve().parent

def plane():
    pts=[v for v in itertools.product(range(3),repeat=3) if next((n for n in v if n),0)==1]
    return [tuple(i for i,v in enumerate(pts) if sum(a*b for a,b in zip(w,v))%3==0) for w in pts]

def optimize(groups):
    masks=[]
    for line in plane():
        options=[[sum(1<<i for i in part) for size in range(1,len(groups[j])+1)
                  for part in itertools.combinations(groups[j],size)] for j in line]
        masks.extend(sum(xs) for xs in itertools.product(*options))
    model=cp_model.CpModel()
    mult=[model.new_int_var(0,12,"") for m in masks]
    active=[model.new_bool_var("") for m in masks]
    for x,t in zip(mult,active):
        model.add(x<=12*t)
    for i,j in itertools.combinations(range(len(masks)),2):
        if not masks[i]&masks[j]:model.add(active[i]+active[j]<=1)
    for bit in range(15):
        model.add(sum(x for m,x in zip(masks,mult) if m & (1<<bit))<=12)
    model.maximize(sum(mult))
    s=cp_model.CpSolver()
    s.parameters.num_search_workers=1
    s.parameters.max_time_in_seconds=25
    t=time.process_time()
    status=s.solve(model)
    return dict(status=s.status_name(status),seconds=time.process_time()-t,
                upper=s.best_objective_bound,points=s.objective_value,
                types=len(masks),memberships=[m for m,x in zip(masks,mult) for _ in range(s.value(x))] if status in (cp_model.OPTIMAL,cp_model.FEASIBLE) else [])
def main():
    tests={"three_copies":[[i,13,14] if i==0 else [i] for i in range(13)],
           "two_pairs":[[0,13],[1,14],*[[i] for i in range(2,13)]]}
    result={k:optimize(g) for k,g in tests.items()}
    (here/"plane-run.json").write_text(json.dumps(result,indent=2))
    print([(k,r["status"],r["points"],r["upper"],r["seconds"]) for k,r in result.items()])
if __name__=="__main__":main()
