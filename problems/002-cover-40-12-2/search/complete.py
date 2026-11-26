"""Branch on complementary transversals, with an integer packing relaxation at each node."""
import argparse
import itertools
import json
import random
import time
from collections import Counter
from pathlib import Path
from ortools.sat.python import cp_model

ROOT = Path(__file__).resolve().parent
FULL = 2**15 - 1

def minimal(masks):
    kept = []
    for x in sorted(set(masks), key=lambda y: (y.bit_count(), y)):
        if all(x & old != old for old in kept):
            kept.append(x)
    return kept

def add_constraint(types, cut):
    """Inclusion-minimal masks hitting the old constraints and cut."""
    options = [1 << i for i in range(15) if cut >> i & 1]
    return minimal(y for x in types for y in ([x] if x & cut else [x | bit for bit in options]))

def pack(types, cap):
    model = cp_model.CpModel()
    xs = [model.new_int_var(0,12,"") for _ in types]
    model.add(sum(xs)==40)
    for i in range(15):
        model.add(sum(x for x,m in zip(xs,types) if m >> i & 1)<=12)
    solver=cp_model.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.max_time_in_seconds=cap
    status=solver.solve(model)
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return "feasible",{m:solver.value(x) for x,m in zip(xs,types) if solver.value(x)}
    return solver.status_name(status).lower(),{}

def solve(seed, node_limit, deadline, rng):
    types=[0]
    for m in sorted(seed,key=int.bit_count): types=add_constraint(types,m)
    stack=[types]
    tried=Counter()
    while stack and sum(tried.values())<node_limit and time.process_time()<deadline:
        current=stack.pop()
        state,pop=pack(current,0.35)
        tried[state]+=1
        if not pop:continue
        conflicts=[(a,b) for a,b in itertools.combinations(pop,2) if not a & b]
        if not conflicts:
            return pop,tried
        a,b=max(conflicts,key=lambda ab:pop[ab[0]]*pop[ab[1]]+rng.random())
        if rng.randrange(2):a,b=b,a
        children=[add_constraint(current,s) for s in (FULL^a,a)]
        # Push the denser child first, leaving the sparser child on top.
        children.sort(key=len,reverse=True)
        stack.extend(children)
    return {},tried

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--cpu",type=int,default=120)
    ap.add_argument("--nodes",type=int,default=60)
    ap.add_argument("--seed",type=int,default=20261125)
    ap.add_argument("--output",type=Path,required=True)
    args=ap.parse_args()
    start=time.process_time()
    rng=random.Random(args.seed)
    seeds=json.loads((ROOT/"source-supports.json").read_text())
    jobs=[]
    for omit in [0,1,2,3]:
        for s in seeds:
            core=minimal(s["masks"])
            fours=[x for x in core if x.bit_count()==4]
            rng.shuffle(fours)
            jobs.append((s["v"],omit,fours[:max(1,len(fours)-omit)]))
    log=[];witness=None
    for v,omit,base in jobs:
        if time.process_time()-start>=args.cpu:break
        pop,tried=solve(base,args.nodes,start+args.cpu,rng)
        log.append(dict(source_v=v,omit=omit,core=base,nodes=dict(tried)))
        if pop:
            witness=[m for m,x in pop.items() for _ in range(x)]
            break
    result=dict(seed=args.seed,cpu_seconds=time.process_time()-start,runs=log,memberships=witness)
    args.output.write_text(json.dumps(result,indent=2),encoding="utf8")
    print("cpu",result["cpu_seconds"],"jobs",len(log),"witness",witness is not None,flush=True)
if __name__=="__main__":main()
