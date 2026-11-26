"""Allow new minimal transversals as point types, enforcing all mutual intersections."""
from collections import Counter
from itertools import combinations
import json,time,sys,random
from pathlib import Path
from ortools.sat.python import cp_model
from complete import add_constraint,minimal
here=Path(__file__).resolve().parent
def decision(pool,seconds):
    pool=sorted({m for m in pool if m.bit_count()>=4})
    model=cp_model.CpModel()
    x=[model.new_int_var(0,(12*m.bit_count()-40)//(m.bit_count()-1),"") for m in pool]
    used=[model.new_bool_var("") for _ in pool]
    for t,b in zip(x,used):model.add(t==0).only_enforce_if(b.Not())
    for i,j in combinations(range(len(pool)),2):
        if not pool[i]&pool[j]:model.add_bool_or([used[i].Not(),used[j].Not()])
    model.add(sum(x)==40)
    model.add(sum(t for m,t in zip(pool,x) if m.bit_count()==4)>=20)
    for i in range(15):model.add(sum(t for m,t in zip(pool,x) if m>>i&1)<=12)
    s=cp_model.CpSolver();s.parameters.num_search_workers=1;s.parameters.max_time_in_seconds=seconds
    status=s.solve(model)
    full=[m for m,t in zip(pool,x) for _ in range(s.value(t))] if status in (cp_model.OPTIMAL,cp_model.FEASIBLE) else []
    return s.status_name(status),full
def main():
    start=time.process_time()
    budget=float(sys.argv[1]); rng=random.Random(623)
    seeds=json.loads((here/"source-supports.json").read_bytes())
    jobs=[]
    for r in (0,1,2):
        todo=[]
        for s in seeds:
            for omit in combinations(minimal(s["masks"]),r):todo.append((s,omit))
        rng.shuffle(todo);jobs+=todo
    log=[];witness=[]
    for s,omit in jobs:
        if time.process_time()-start>=budget:break
        stem=[m for m in minimal(s["masks"]) if m not in omit]
        trans=[0]
        for m in stem:trans=add_constraint(trans,m)
        pool=set(s["masks"])|set(trans)
        status,witness=decision(pool,.45)
        log.append([s["v"],omit,len(pool),status])
        if witness:break
    result=dict(cpu_seconds=time.process_time()-start,runs=log,memberships=witness)
    (here/"augmentation-run.json").write_text(json.dumps(result,indent=1))
    print(len(log),Counter(r[-1] for r in log),result["cpu_seconds"],bool(witness))
if __name__=="__main__": main()
