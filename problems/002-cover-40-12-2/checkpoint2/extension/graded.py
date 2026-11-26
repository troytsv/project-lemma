"""Certify exact-doubled-count cases by branching on distinct residual four-types."""
import argparse,sys,itertools,time,json,math
from collections import Counter
from fractions import Fraction
from pathlib import Path
from ortools.linear_solver import pywraplp
from prove import FULL,add_constraint
FOURS=[m for m in range(32768) if m.bit_count()==4]
def least_large(core):
    masks=[]
    for m in range(1,32768):
        if m.bit_count()<5:continue
        hits=[m&t for t in core]
        if not all(hits):continue
        if m.bit_count()>5:
            essential=0
            for hit in hits:
                if hit.bit_count()==1:essential|=hit
            if essential!=m:continue
        masks.append(m)
    return sorted(masks,key=lambda m:(m.bit_count(),m))
def relax(patterns,cap,columns,upper,need):
    if not patterns or min(cap)<0:return ["immediate"],None
    lp=pywraplp.Solver.CreateSolver("GLOP")
    x=[lp.NumVar(0,u,"") for u in upper]
    rows=[lp.Add(sum(v*c[i] for v,c in zip(x,columns) if c[i])<=b) for i,b in enumerate(cap)]
    lp.Maximize(sum(x));assert lp.Solve()==lp.OPTIMAL
    y=[Fraction(max(0,c.dual_value())).limit_denominator(10000) for c in rows]
    d=math.lcm(*(f.denominator for f in y));p=[int(d*f) for f in y]
    objective=sum(a*b for a,b in zip(p,cap))
    objective+=sum(u*max(0,d-sum(a*b for a,b in zip(p,c))) for u,c in zip(upper,columns))
    if objective<d*need:return ["dual",d,p],None
    return None,[v.solution_value() for v in x]
class Graded:
    def __init__(self,core,seconds):
        self.core=core;self.deadline=time.process_time()+seconds;self.nodes=0
    def visit(self,singles,small,large):
        if time.process_time()>self.deadline:raise TimeoutError
        self.nodes+=1
        fixed=self.core*2+singles
        need=40-len(fixed);protected=self.core+singles
        cap=[12-sum(m>>i&1 for m in fixed) for i in range(15)]
        cap += [8-sum((t&m).bit_count()-1 for m in fixed) for t in protected]
        cap.append(20)
        def column(m):
            return [m>>i&1 for i in range(15)]+[(m&t).bit_count()-1 for t in protected]+[m.bit_count()-4]
        def possible(m):
            v=column(m)
            return all(0<=a<=b for a,b in zip(v,cap))
        small=[m for m in small if possible(m) and sum((m&t).bit_count()-1 for t in fixed)<=5]
        large=[m for m in large if possible(m)]
        if len(small)+20<need:return ["few"],None
        patterns=small+large
        columns=list(map(column,patterns));room=cap.copy();limits=[1]*len(small)+[12]*len(large)
        extra=[]
        for iteration in range(4):
            proof,vals=relax(patterns,room,columns,limits,need)
            if proof:return (["cert",extra,proof] if extra else proof),None
            if not self.strong or iteration==3:break
            from clique_cuts import generate,coefficients
            cuts=generate(small,vals,fixed,extra)
            if not cuts:break
            for cut in cuts:
                coeff,rhs=coefficients(cut,small,fixed)
                for col,v in zip(columns,coeff+[0]*len(large)):col.append(v)
                room.append(rhs)
            extra.extend(cuts)
        active=[i for i,v in enumerate(vals) if v>0.00001]
        lows=[i for i in active if i<len(small)]
        if lows:
            def priority(i):
                return sum(vals[j]*(4 if not patterns[i]&patterns[j] else
                    max(0,(patterns[i]&patterns[j]).bit_count()-1)) for j in active if j!=i)
            i=max(lows,key=priority);m=patterns[i];other=[q for q in small if q!=m]
            left,sol=self.visit(singles+[m],other,add_constraint(large,m))
            if sol:return None,sol
            right,sol=self.visit(singles,other,large)
            if sol:return None,sol
            return ["low",m,left,right],None
        # Up to 20 higher-rank points remain. Use complementary transversals for disjoint support.
        pairs=[(i,j) for i,j in itertools.combinations(active,2) if not patterns[i]&patterns[j]]
        if pairs:
            i,j=max(pairs,key=lambda ab:vals[ab[0]]*vals[ab[1]]);cut=patterns[i]
            children=[]
            for t in (cut,FULL^cut):
                branch,sol=self.visit(singles,[m for m in small if m&t],add_constraint(large,t))
                if sol:return None,sol
                children.append(branch)
            return ["cut",cut,*children],None
        # Exact integer packing in this intersecting subfamily can produce a real witness.
        from ortools.sat.python import cp_model
        model=cp_model.CpModel();used=[patterns[j] for j in active]
        xs=[model.new_int_var(0,12,"") for _ in used]
        model.add(sum(xs)==need)
        for j,c in enumerate(cap):model.add(sum(column(m)[j]*x for m,x in zip(used,xs))<=c)
        solver=cp_model.CpSolver();solver.parameters.num_search_workers=1;solver.parameters.max_time_in_seconds=.2
        status=solver.solve(model)
        if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None,fixed+[m for m,x in zip(used,xs) for _ in range(solver.value(x))]
        # The LP failed to separate this integer packing. Leave a gap rather than prune.
        raise TimeoutError
    def run(self):
        return self.visit([],FOURS,least_large(self.core))
def main():
    ap=argparse.ArgumentParser();ap.add_argument("input",type=Path);ap.add_argument("output",type=Path)
    ap.add_argument("--strong",action="store_true");ap.add_argument("--seconds",type=float,default=6);ap.add_argument("--total",type=float,default=35)
    a=ap.parse_args();start=time.process_time();out=[]
    for core in json.loads(a.input.read_bytes()):
        if time.process_time()-start>=a.total:break
        t=time.process_time();engine=Graded(core,min(a.seconds,start+a.total-t))
        engine.strong=a.strong
        try:proof,w=engine.run()
        except TimeoutError:proof,w=None,None
        out.append(dict(core=core,proof=proof,witness=w,cpu=time.process_time()-t,nodes=engine.nodes))
        if w:
            assert len(w)==40 and all(m&n for m,n in itertools.combinations(w,2)) and all(sum(m>>i&1 for m in w)<=12 for i in range(15))
            break
    a.output.write_text(json.dumps(out,separators=(",",":")))
    print([(bool(r["proof"]),bool(r["witness"]),r["nodes"],r["cpu"]) for r in out])
if __name__=="__main__":main()
