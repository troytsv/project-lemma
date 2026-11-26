"""Reserve two unrestricted blocks and require the points in neither to be plane lines."""
import itertools,json,time,sys
from collections import Counter
from pathlib import Path
from ortools.sat.python import cp_model
from plane import plane
from complete import add_constraint
here=Path(__file__).resolve().parent
def permutations(lines):
    pts=[v for v in itertools.product(range(3),repeat=3) if next((n for n in v if n),0)==1]
    def normalize(v):
        k=next(n%3 for n in v if n%3)
        return tuple(k*n%3 for n in v)
    def transform(v):
        x,y,z=v
        return [(y,z,x),(x+y,y,z),(-x,y,z),(y,x,z)]
    result=[]
    for k in range(4):
        perm=[pts.index(normalize(transform(v)[k])) for v in pts]
        result.append([lines.index(sum(1<<perm[i] for i in range(13) if m>>i&1)) for m in lines])
    return result
def white_representatives(lines):
    moves=permutations(lines);seen=set();reps=[]
    for w in range(1<<13):
        if w.bit_count()<8 or w in seen:continue
        stack=[w];seen.add(w)
        while stack:
            t=stack.pop()
            for mv in moves:
                u=sum(1<<mv[i] for i in range(13) if t>>i&1)
                if u not in seen:stack.append(u);seen.add(u)
        reps.append(w)
    return reps
def model_for(lines,w,mode):
    white=[m for i,m in enumerate(lines) if w>>i&1]
    def hits(m):return all(m&t for t in white)
    trans=[0]
    for m in white:trans=add_constraint(trans,m)
    if mode=="line":
        middle={p for m in lines for p in range(1<<13) if p&m==p and p.bit_count()>=3 and hits(p)}
        both={p for m in lines for p in range(1<<13) if p&m==p and p.bit_count()>=2 and hits(p)}
    else:
        middle={m for m in range(1<<13) if 3<=m.bit_count()<=4 and hits(m)}|set(trans)
        both=set(trans)
    masks=[*white,*[m|1<<13 for m in middle],*[m|1<<14 for m in middle],*[m|3<<13 for m in both]]
    model=cp_model.CpModel()
    x={m:model.new_int_var(int(m in white),(12*m.bit_count()-40)//(m.bit_count()-1),"") for m in masks if m.bit_count()>=4}
    model.add(sum(x.values())==40)
    model.add(sum(t for m,t in x.items() if m.bit_count()==4)>=20)
    for i in range(15):model.add(sum(t for m,t in x.items() if m>>i&1)<=12)
    # All potential conflicts lie across the two single-extra-block classes.
    us={m:model.new_bool_var("") for m in middle if m|1<<13 in x}
    vs={m:model.new_bool_var("") for m in us}
    for m in us:
        model.add(x[m|1<<13]==0).only_enforce_if(us[m].Not())
        model.add(x[m|1<<14]==0).only_enforce_if(vs[m].Not())
    for m,u in us.items():
        for n,v in vs.items():
            if not m&n:model.add_bool_or([u.Not(),v.Not()])
    return model,x
def main():
    start=time.process_time()
    lines=[sum(1<<i for i in t) for t in plane()]
    reps=white_representatives(lines);log=[];witness=None
    for mode in ["line","extended"]:
        for w in sorted(reps,key=int.bit_count):
            model,x=model_for(lines,w,mode)
            s=cp_model.CpSolver();s.parameters.num_search_workers=1;s.parameters.max_time_in_seconds=2
            status=s.solve(model)
            log.append((mode,w,len(x),s.status_name(status)))
            if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
                witness=[m for m,t in x.items() for _ in range(s.value(t))];break
            if time.process_time()-start>float(sys.argv[1]):break
        if witness or time.process_time()-start>float(sys.argv[1]):break
    res=dict(representatives=len(reps),runs=log,cpu_seconds=time.process_time()-start,memberships=witness)
    (here/"reservoir-run.json").write_text(json.dumps(res,indent=1))
    print(len(reps),len(log),Counter(r[-1] for r in log),res["cpu_seconds"],bool(witness))
if __name__=="__main__":main()
