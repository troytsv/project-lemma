"""Enumerate first the singleton four-types meeting a doubled core exactly once."""
from collections import Counter
import argparse
import json
import sys
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"checkpoint3"))
from low_search import Search,cores_for,members

class Layers(Search):
    def __init__(self,core,n,seconds):
        super().__init__(core,n,seconds)
        self.population=n
        self.clean=sum(1<<i for i,h in enumerate(self.fixed_cost) if sum(h)==0)
        self.positive=self.all ^ self.clean
        self.totals=Counter()
        self.in_clean=True
        self.matches=0
    def run_layer(self,z):
        self.n=2*len(self.core)+z
        self.gram=0
        return self.search([],self.clean,[2]*len(self.core),[],self.base_deg,[12]*15,0)
    def accept(self,chosen,core_room,spares,degree):
        if not self.in_clean:
            self.matches+=1
            self.seen=[self.p[i] for i in chosen]
            return True
        self.totals[len(chosen)]+=1
        target=self.population-2*len(self.core)-len(chosen)
        if target<0:return False
        live=self.positive
        fixed=self.core*2+[self.p[i] for i in chosen]
        # Each positive singleton consumes at least one of the 2d available
        # excess units. A cost-two type needs at least one slack unit.
        if target+1>sum(core_room):
            live &= sum(1<<i for i,c in enumerate(self.fixed_cost) if sum(c)==1)
        for i in chosen:
            live &= self.adj[i]
        for i,b in zip(chosen,spares):
            if b==0:live &= ~self.tight[i]
        for j,deg in enumerate(degree):
            if deg==12:live &= ~self.by_coord[j]
        # Reconstruct incidence limits from the whole marked clean subfamily.
        limits=[12]*15
        for i,m in enumerate(fixed):
            for t in fixed[:i]:
                if (m&t).bit_count()!=3:continue
                for bit in (m&~t,t&~m):
                    j=bit.bit_length()-1
                    limits[j]=min(limits[j],2 if m in self.core or t in self.core else 4)
        if any(v>l for v,l in zip(degree,limits)):return False
        for j,lim in enumerate(limits):
            if degree[j]==lim:live &= ~self.by_coord[j]
        old=self.n
        self.n=self.population;self.in_clean=False
        try:
            return self.search(chosen,live,core_room,spares,degree,limits,0)
        finally:self.n=old;self.in_clean=True

def run(n,seconds):
    out=[]
    for core in cores_for("four"):
        start=time.process_time();s=Layers(core,n,seconds);d=len(core)
        low=max(0,n-4*d);high=n-2*d;log=[]
        for z in range(low,high+1):
            # If z clean singles are impossible, no bigger clean subfamily can occur.
            before=s.totals[z]
            try:found=s.run_layer(z)
            except TimeoutError:status="timeout";break
            log.append([z,s.totals[z]-before])
            if found:status="low support";break
            if s.totals[z]==before:status="exhausted";break
        else:status="exhausted"
        row=dict(core=core,n=n,status=status,clean_counts=log,nodes=s.nodes,
                 cpu=time.process_time()-start,support=s.seen)
        out.append(row);print(n,status,log,s.nodes,row["cpu"],flush=True)
    return out

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("n",type=int);ap.add_argument("--seconds",type=float,default=10)
    ap.add_argument("--output",type=Path)
    args=ap.parse_args();rows=run(args.n,args.seconds)
    if args.output:args.output.write_text(json.dumps(rows,indent=1))
