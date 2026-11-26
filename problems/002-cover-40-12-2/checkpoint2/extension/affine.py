"""The pencil-free nine-core, split by singleton usage on the three unused coordinates."""
import itertools,json,sys,time
from pathlib import Path
from prove import Extension,FULL
HERE=Path(__file__).resolve().parent
def affine_data(core):
    active=0
    for m in core:active|=m
    free=[1<<i for i in range(15) if not (active>>i&1)]
    cl=[m for m in range(1,FULL+1) if m&active==m and m.bit_count()==3 and all(m&t for t in core)]
    assert len(free)==3 and len(cl)==4 and sum(cl)==active
    return free,cl,active

def labels():
    # Sorted multiplicities of used singleton labels determine the orbit under S3 x S4.
    return [(-1,-1,-1),(0,-1,-1),(0,0,-1),(0,1,-1),(0,0,0),(0,0,1),(0,1,2)]

class Affine(Extension):
    def __init__(self,core,label,budget):
        super().__init__(core,budget)
        self.free,self.cl,self.active=affine_data(core)
        self.label=label
        singles=[self.cl[j]|f for f,j in zip(self.free,label) if j>=0]
        self.fixed=[m for m in core for _ in range(2)]+singles
        self.core=core+singles
        self.need=40-len(self.fixed)
        self.cap=[12-sum(m>>i&1 for m in self.fixed) for i in range(15)]
        self.cap += [12*t.bit_count()-40-sum((m&t).bit_count()-1 for m in self.fixed) for t in self.core]
    def allowed(self,m):
        if m.bit_count()<4:return False
        proj=self.active&m
        if proj in self.cl and (m&~self.active) in self.free:
            if self.label[self.free.index(m&~self.active)]!=self.cl.index(proj):return False
        return all(1<=(t&m).bit_count() and (t&m).bit_count()-1<=v for t,v in zip(self.core,self.cap[15:]))
    def run(self):
        good={m for m in range(1,FULL+1) if self.allowed(m)}
        # Feasibility conditions combine an upward closed hit/rank/menu condition with downward budget caps.
        minimal=[m for m in good if all((m^(1<<i)) not in good for i in range(15) if m>>i&1)]
        # explore's cheap filter is valid for the nine doubled patterns but not for singleton pivots.
        # The extra rows in the LP enforce the true residual budgets instead.
        return self.branch(sorted(minimal,key=lambda m:(m.bit_count(),m)))
    def branch(self,masks):
        from complete import add_constraint
        from collections import Counter
        masks=[m for m in masks if self.allowed(m)]
        if not masks:return ["empty"],None
        proof,pts=self.packing(masks,self.columns(masks),[0]*len(masks),[12]*len(masks))
        if proof:return ["pack",proof],None
        freq=Counter(pts)
        conflicts=[(a,b) for a,b in itertools.combinations(freq,2) if not a&b]
        if not conflicts:return None,self.fixed+pts
        a,b=max(conflicts,key=lambda ab:freq[ab[0]]*freq[ab[1]])
        l,w=self.branch(add_constraint(masks,a))
        if w:return None,w
        r,w=self.branch(add_constraint(masks,FULL^a))
        if w:return None,w
        return ["cut",a,l,r],None
def main():
    core=json.loads((HERE.parent/"enumeration/nine_line_representatives.json").read_bytes())[-1]
    out=[]
    for label in labels():
        t=time.process_time()
        try:proof,w=Affine(core,label,float(sys.argv[1])).run()
        except TimeoutError:proof,w=None,None
        out.append(dict(core=core,label=label,proof=proof,witness=w,cpu=time.process_time()-t))
        if w:break
    (HERE/"affine.json").write_text(json.dumps(out,separators=(",",":")))
    print([(r["label"],bool(r["proof"]),bool(r["witness"]),r["cpu"]) for r in out])
if __name__=="__main__":main()
