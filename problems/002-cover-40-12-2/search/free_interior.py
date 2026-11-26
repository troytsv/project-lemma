"""Vary the exterior incidence family while allowing completely arbitrary interior point types."""
import json,time,random,itertools,sys
from pathlib import Path
from collections import Counter
from plane_frontier import solve,add_constraint,FULL
here=Path(__file__).resolve().parent

def run(W,deadline):
    D=[0]
    for m in W:D=add_constraint(D,m)
    stack=[(D,D)];nodes=Counter()
    while stack and time.process_time()<deadline:
        U,V=stack.pop()
        status,pop=solve(W,U,V,D,deadline);nodes[status]+=1
        if not pop:continue
        freq=Counter(pop)
        conf=[(a,b) for a,b in itertools.combinations(freq,2) if not a&b]
        if not conf:return "witness",pop,nodes
        m,n=max(conf,key=lambda t:freq[t[0]]*freq[t[1]])
        if m&16384:m,n=n,m
        t=m&FULL
        stack.extend([(U,add_constraint(V,t)),(add_constraint(U,FULL^t),V)])
    return ("open" if stack or nodes["UNKNOWN"] else "exhausted"),[],nodes

def main():
    start=time.process_time();budget=float(sys.argv[1]);rng=random.Random(15)
    seeds=json.loads((here/"repair-seeds.json").read_bytes())
    bases=[]
    for src,members in seeds.items():
        for i,j in itertools.combinations(range(15),2):
            rest=[b for b in range(15) if b not in (i,j)]
            freq=Counter(sum(1<<k for k,t in enumerate(rest) if m>>t&1) for m in members if not (m>>i&1 or m>>j&1))
            if not freq or min(m.bit_count() for m in freq)<4:continue
            bases.append((src,i,j,list(freq)))
    rng.shuffle(bases);result=[];witness=[];seen=set()
    for src,i,j,old in bases:
        if time.process_time()-start>=budget:break
        near=[m for m in range(1,8192) if m not in old and m.bit_count()==4 and all(m&q for q in old)]
        rng.shuffle(near)
        changes=[old]+[old+[m] for m in near[:2]]
        if len(old)>1:
            stem=old.copy();stem.remove(rng.choice(old))
            new=[m for m in range(1,8192) if m not in old and m.bit_count() in (4,5) and all(m&q for q in stem)]
            changes.append(stem)
            if new:changes.append(stem+[rng.choice(new)])
        for W in changes:
            key=tuple(sorted(W))
            if key in seen:continue
            seen.add(key)
            if sum((12*m.bit_count()-40)//(m.bit_count()-1) for m in W)<16:continue
            verdict,witness,nodes=run(W,min(start+budget,time.process_time()+.9))
            result.append(dict(source=src,removed=[i,j],exterior=W,status=verdict,nodes=nodes))
            if witness or time.process_time()-start>=budget:break
        if witness:break
    data=dict(cpu_seconds=time.process_time()-start,runs=result,memberships=witness)
    (here/"free-interior-run.json").write_text(json.dumps(data,separators=(",",":")))
    print(len(result),Counter(t["status"] for t in result),data["cpu_seconds"],bool(witness),flush=True)
if __name__=="__main__":main()
