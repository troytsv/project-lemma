"""Exhaust rank-four supports for a fixed linear doubled core and a population target."""
import argparse
import json
import time
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CAT = ROOT.parent / "checkpoint2" / "enumeration"

def cores_for(name):
    if name != "four":
        return json.loads((CAT/(name+"_line_representatives.json")).read_bytes())
    # A repeated intersection coordinate occurs on four lines, three, or none.
    groups = [[(0,1,2,3)],[(0,1,2)],[]]
    rows = []
    for diagonals in groups:
        columns = list(diagonals)
        columns.extend(pair for pair in combinations(range(4),2)
                       if not any(set(pair)<=set(g) for g in diagonals))
        for j in range(4):
            columns.extend([(j,)]*(4-sum(j in col for col in columns)))
        rows.append([sum(1<<i for i,col in enumerate(columns) if j in col) for j in range(4)])
    return rows

def members(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low

class Search:
    def __init__(self,core,n,seconds):
        self.core, self.n = core,n
        self.deadline = time.process_time()+seconds
        self.nodes = 0
        self.gram = max(0,(961*n*n-20370*n-18900*len(core)+6299)//6300)
        pool = []
        for row in combinations(range(15),4):
            mask = sum(1<<i for i in row)
            hits = [(mask&t).bit_count() for t in core]
            if 0 in hits or mask in core or 2*(sum(hits)-len(core))>5:
                continue
            pool.append(mask)
        # Search the most constrained types first within a colour class.
        self.p = sorted(pool,key=lambda m:sum((m&t).bit_count() for t in core))
        self.all = (1<<len(pool))-1
        self.by_coord = [sum(1<<j for j,m in enumerate(self.p) if m>>i&1) for i in range(15)]
        self.base_deg = [2*sum(t>>i&1 for t in core) for i in range(15)]
        self.cost = [[(a&b).bit_count()-1 for b in self.p] for a in self.p]
        self.fixed_cost = [[(a&t).bit_count()-1 for t in core] for a in self.p]
        self.tight = [sum(1<<j for j,c in enumerate(row) if c>=1) for row in self.cost]
        self.adj = [sum(1<<j for j,c in enumerate(row) if i!=j and c>=0 and
                      c+2*sum(self.fixed_cost[i])<=5 and c+2*sum(self.fixed_cost[j])<=5)
                    for i,row in enumerate(self.cost)]
        self.corehits = [sum(1<<j for j,h in enumerate(self.fixed_cost) if h[i]) for i in range(len(core))]
        self.seen = None

    def color(self, pool):
        order,colors = [],[]
        c = 0
        while pool:
            c += 1
            eligible = pool
            while eligible:
                bit = eligible & -eligible
                i = bit.bit_length()-1
                order.append(i); colors.append(c)
                pool ^= bit
                eligible &= pool & ~self.adj[i]
        return order,colors

    def search(self,chosen,pool,core_room,spares,degree,limit,pairs):
        self.nodes += 1
        if self.nodes%256==0 and time.process_time()>self.deadline:
            raise TimeoutError
        need = self.n-2*len(self.core)-len(chosen)
        if need==0:
            if pairs>=self.gram:
                return self.accept(chosen,core_room,spares,degree)
            return False
        if pool.bit_count()<need:
            return False
        order,colors = self.color(pool)
        for i,c in zip(reversed(order),reversed(colors)):
            if c<need:
                break
            pool ^= 1<<i
            mask = self.p[i]
            new = pool & self.adj[i]
            if new.bit_count()<need-1:
                continue
            delta = [self.cost[i][j] for j in chosen]
            rem = 5-2*sum(self.fixed_cost[i])-sum(delta)
            if rem<0 or any(extra>room for extra,room in zip(delta,spares)):
                continue
            room = [r-v for r,v in zip(core_room,self.fixed_cost[i])]
            if min(room,default=0)<0:
                continue
            for j,r in enumerate(room):
                if r==0:
                    new &= ~self.corehits[j]
            spare = [r-v for r,v in zip(spares,delta)]
            for j,r in zip(chosen,spare):
                if r==0:
                    new &= ~self.tight[j]
            if rem==0:
                new &= ~self.tight[i]
            ds = [t for v,t in zip(self.fixed_cost[i],self.core) if v==2]
            ss = [self.p[j] for j,v in zip(chosen,delta) if v==2]
            if len(ds)+len(ss)>1:
                continue
            limits = limit.copy()
            for partner in ds+ss:
                cap = 2 if ds else 4
                a,b = (mask & ~partner).bit_length()-1,(partner & ~mask).bit_length()-1
                limits[a],limits[b] = min(limits[a],cap),min(limits[b],cap)
                # All points in the two-block intersection have rank at least five.
                if any(t>>a&1 and t>>b&1 for t in self.core+[self.p[j] for j in chosen]):
                    break
                new &= ~(self.by_coord[a]&self.by_coord[b])
            else:
                deg = [v+(mask>>j&1) for j,v in enumerate(degree)]
                if any(v>lim for v,lim in zip(deg,limits)):
                    continue
                for j,(v,lim) in enumerate(zip(deg,limits)):
                    if v==lim:
                        new &= ~self.by_coord[j]
                if self.search(chosen+[i],new,room,spare+[rem],deg,limits,pairs+2*len(ds)+len(ss)):
                    return True
        return False

    def accept(self,chosen,core_room,spares,degree):
        self.seen = [self.p[i] for i in chosen]
        return True

    def run(self):
        return self.search([],self.all,[2]*len(self.core),[],self.base_deg,[12]*15,0)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n",type=int,default=27)
    ap.add_argument("--seconds",type=float,default=5)
    ap.add_argument("--sizes",nargs="+",default=["six","five"])
    ap.add_argument("--output",type=Path)
    args = ap.parse_args()
    rows=[]
    for name in args.sizes:
        cores=cores_for(name)
        for idx,core in enumerate(cores,1):
            start=time.process_time()
            search=Search(core,args.n,args.seconds)
            try: status="support" if search.run() else "exhausted"
            except TimeoutError: status="timeout"
            row=dict(n=args.n,core=core,idx=idx,status=status,nodes=search.nodes,
                     cpu=time.process_time()-start,singles=search.seen)
            print(name,idx,status,search.nodes,row["cpu"],flush=True)
            rows.append(row)
    if args.output:
        args.output.write_text(json.dumps(rows,indent=1))
if __name__=="__main__":
    main()
