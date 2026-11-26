"""Find completions or finite proof trees for fixed doubled patterns. One solver thread."""
import argparse,itertools,json,math,sys,time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from ortools.linear_solver import pywraplp
from ortools.sat.python import cp_model
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"search"))
from complete import add_constraint
FULL=(1<<15)-1

class Extension:
    def __init__(self,core,seconds):
        self.core=core
        self.need=40-2*len(core)
        self.cap=[12-2*sum(m>>i&1 for m in core) for i in range(15)]+[2]*len(core)
        self.deadline=time.process_time()+seconds
    def columns(self,masks):
        return [[m>>i&1 for i in range(15)]+[(m&t).bit_count()-1 for t in self.core] for m in masks]
    def packing(self,masks,columns,lo,hi):
        if time.process_time()>self.deadline:raise TimeoutError
        room=[r-sum(l*col[i] for l,col in zip(lo,columns)) for i,r in enumerate(self.cap)]
        if min(room)<0:return ["over"],None
        lp=pywraplp.Solver.CreateSolver("GLOP")
        x=[lp.NumVar(0,u-l,"") for l,u in zip(lo,hi)]
        cons=[lp.Add(sum(v*col[i] for v,col in zip(x,columns) if col[i])<=r) for i,r in enumerate(room)]
        lp.Maximize(sum(x));assert lp.Solve()==lp.OPTIMAL
        prices=[Fraction(max(0,c.dual_value())).limit_denominator(10000) for c in cons]
        d=math.lcm(*(p.denominator for p in prices))
        prices=[int(d*q) for q in prices]
        bound=d*sum(lo)+sum(a*b for a,b in zip(prices,room))
        bound+=sum((u-l)*max(0,d-sum(a*b for a,b in zip(prices,col))) for l,u,col in zip(lo,hi,columns))
        if bound<self.need*d:return ["dual",d,prices],None
        vals=[l+xv.solution_value() for l,xv in zip(lo,x)]
        if all(abs(v-round(v))<1e-7 for v in vals):
            count=list(map(round,vals))
            assert sum(count)>=self.need and all(sum(n*c[i] for n,c in zip(count,columns))<=r for i,r in enumerate(self.cap))
            return None,[m for m,n in zip(masks,count) for _ in range(n)][:self.need]
        j=max(range(len(vals)),key=lambda i:abs(vals[i]-round(vals[i])))
        k=math.floor(vals[j])
        left,sol=self.packing(masks,columns,lo,hi[:j]+[k]+hi[j+1:])
        if sol:return None,sol
        right,sol=self.packing(masks,columns,lo[:j]+[k+1]+lo[j+1:],hi)
        if sol:return None,sol
        return ["branch",j,k,left,right],None
    def explore(self,masks):
        # A residual mask alone cannot exceed the two surplus units of any fixed pattern.
        masks=[m for m in masks if all((m&t).bit_count()<=3 for t in self.core)]
        if not masks:return ["empty"],None
        tree,points=self.packing(masks,self.columns(masks),[0]*len(masks),[12]*len(masks))
        if tree:return ["pack",tree],None
        freq=Counter(points)
        conflicts=[(a,b) for a,b in itertools.combinations(freq,2) if not a&b]
        if not conflicts:return None,[t for t in self.core for _ in range(2)]+points
        a,b=max(conflicts,key=lambda pair:freq[pair[0]]*freq[pair[1]])
        # Either every point hits a, or one lies outside a and all points hit its complement.
        left,sol=self.explore(add_constraint(masks,a))
        if sol:return None,sol
        right,sol=self.explore(add_constraint(masks,FULL^a))
        if sol:return None,sol
        return ["cut",a,left,right],None
    def run(self):
        masks=[0]
        for t in self.core:masks=add_constraint(masks,t)
        return self.explore(masks)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("input",type=Path);ap.add_argument("output",type=Path)
    ap.add_argument("--seconds",type=float,default=8);ap.add_argument("--total",type=float,default=75)
    args=ap.parse_args();start=time.process_time();out=[]
    for core in json.loads(args.input.read_bytes()):
        if time.process_time()-start>=args.total:break
        t=time.process_time()
        try:proof,witness=Extension(core,min(args.seconds,start+args.total-t)).run()
        except TimeoutError:proof,witness=None,None
        out.append(dict(core=core,proof=proof,witness=witness,cpu=time.process_time()-t))
        if witness:break
    args.output.write_text(json.dumps(out,separators=(",",":")))
    print(len(out),Counter("excluded" if r["proof"] else "witness" if r["witness"] else "timeout" for r in out),time.process_time()-start)
if __name__=="__main__":main()
