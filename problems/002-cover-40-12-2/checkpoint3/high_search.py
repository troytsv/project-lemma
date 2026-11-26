"""Extend low supports with rank-five and (at n=21) one rank-six point."""
from functools import lru_cache
from collections import Counter
from itertools import combinations
import time,json
from low_search import ROOT,Search,cores_for,members

class High(Search):
    def __init__(self,core,n,seconds):
        super().__init__(core,n,seconds)
        self.leaves=0
        self.obstructions=Counter()
        self.high=[m for m in range(32768) if 5<=m.bit_count()<=n-15 and all(m&t for t in core)]
        self.ranks={r:sum(1<<i for i,m in enumerate(self.high) if m.bit_count()==r) for r in (5,6)}
        self.within=lru_cache(None)(self.within)
        self.coords=[sum(1<<j for j,m in enumerate(self.high) if m>>i&1) for i in range(15)]
    def within(self,t,room):
        return sum(1<<j for j,m in enumerate(self.high) if 1<=(m&t).bit_count()<=room+1)
    def accept(self,chosen,core_room,spares,degree):
        self.leaves+=1
        small=[self.p[i] for i in chosen]
        available=(1<<len(self.high))-1
        for t,r in sorted(zip(self.core+small,core_room+spares),key=lambda tr:tr[1]):
            available &= self.within(t,r)
            if not available:
                self.obstructions["empty"]+=1
                return False
        for i,load in enumerate(degree):
            if load==12:available &= ~self.coords[i]
        n_high=40-self.n
        rows=[(self.coords[i],12-load) for i,load in enumerate(degree)]
        for t,r in zip(self.core+small,core_room+spares):
            if r:
                # A positive remaining excess requires some high point meeting t twice.
                if not (available & ~self.within(t,0)):
                    self.obstructions["unfillable surplus"]+=1
                    return False
        counts={5:n_high-(self.n-20),6:self.n-20}
        for masks,wanted in rows:
            lo=sum(c for r,c in counts.items() if not (available & self.ranks[r] & ~masks))
            hi=sum(c for r,c in counts.items() if available & self.ranks[r] & masks)
            if not lo<=wanted<=hi:
                self.obstructions["coordinate"]+=1
                return False
        self.seen=small
        return True

if __name__=="__main__":
    out=[]
    for n in (20,21):
        for name in ("six","five"):
            for i,c in enumerate(cores_for(name),1):
                if (name,i) in (("five",2),("six",4)):continue
                t=time.process_time()
                eng=High(c,n,4)
                try:status="local candidate" if eng.run() else "exhausted"
                except TimeoutError:status="timeout"
                r=dict(n=n,core=c,idx=i,status=status,nodes=eng.nodes,leaves=eng.leaves,
                       pruned=eng.obstructions,singles=eng.seen,cpu=time.process_time()-t)
                out.append(r)
                print(n,name,i,status,eng.leaves,eng.nodes,r["cpu"],flush=True)
    (ROOT/"high.json").write_text(json.dumps(out,indent=1))
