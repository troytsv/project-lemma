"""Exact completion of selected block columns with the other columns fixed."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import json,random,time,sys
from ortools.sat.python import cp_model
here=Path(__file__).resolve().parent

def complete(members,free):
    mask=sum(1<<i for i in free)
    frozen=[m&~mask for m in members]
    model=cp_model.CpModel()
    x=[[model.new_bool_var("") for j in free] for m in members]
    for j in range(len(free)):model.add(sum(row[j] for row in x)<=12)
    for a,b in combinations(range(40),2):
        if frozen[a]&frozen[b]:continue
        hits=[]
        for va,vb in zip(x[a],x[b]):
            h=model.new_bool_var("")
            model.add_implication(h,va);model.add_implication(h,vb);hits.append(h)
        model.add_bool_or(hits)
    # Every point needs at least four memberships; equal frozen rows can be permuted.
    groups=defaultdict(list)
    for i,m in enumerate(frozen):
        model.add(sum(x[i])>=4-m.bit_count())
        groups[m].append(i)
    for ids in groups.values():
        for a,b in zip(ids,ids[1:]):
            model.add(sum((1<<t)*(u-v) for t,(u,v) in enumerate(zip(x[a],x[b])))<=0)
    s=cp_model.CpSolver();s.parameters.num_search_workers=1;s.parameters.max_time_in_seconds=.65
    status=s.solve(model)
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return "witness",[frozen[i]|sum(1<<t for j,t in enumerate(free) if s.value(x[i][j])) for i in range(40)]
    return s.status_name(status),[]
def main():
    start=time.process_time()
    seed=json.loads((here/"repair-seeds.json").read_bytes())
    rng=random.Random(40012);jobs=[]
    for n in (3,4,5,6):
        batch=[]
        for src,members in seed.items():
            heavy={i for i in range(15) if sum(m>>i&1 for m in members)>12}
            for free in combinations(range(15),n):
                if heavy<=set(free):batch.append((src,free))
        rng.shuffle(batch);jobs.append(batch)
    logs=[];witness=[]
    # Interleave neighborhood sizes so a short budget also tests wider repairs.
    for batch in zip(*jobs):
        for src,free in batch:
            status,witness=complete(seed[src],free)
            logs.append((src,free,status))
            if witness or time.process_time()-start>=float(sys.argv[1]):break
        if witness or time.process_time()-start>=float(sys.argv[1]):break
    data=dict(cpu_seconds=time.process_time()-start,runs=logs,memberships=witness)
    (here/"block-run.json").write_text(json.dumps(data,indent=1))
    print(len(logs),Counter(r[-1] for r in logs),data["cpu_seconds"],bool(witness))
if __name__=="__main__":main()
