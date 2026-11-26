"""Decide covers invariant under a permutation of the blocks of cycle shape (5,5,5)."""
import itertools,json,time,sys
from collections import Counter,defaultdict
from pathlib import Path
ROOT=Path(__file__).resolve().parent
FULL=2**15-1
CYCLES=(31,31<<5,31<<10)
ANCHOR=7|32
def rotate(m):
    return ((m<<1)&(FULL^(1|32|1024)))|((m>>4)&(1|32|1024))
def orbit(m):
    o={m}
    for _ in range(4):
        m=rotate(m);o.add(m)
    return tuple(sorted(o))
def profile(m):
    return tuple((m&c).bit_count() for c in CYCLES)

def search(cpu):
    start=time.process_time()
    seen=set()
    orbs=[]
    anchor=orbit(ANCHOR)
    for m in range(1,FULL+1):
        if m in seen:continue
        o=orbit(m);seen.update(o)
        if len(o)==1 or not 4<=m.bit_count()<=8:continue
        if not all(m&t for t in o) or not all(m&t for t in anchor):continue
        orbs.append(o)
    index={m:i for i,o in enumerate(orbs) for m in o}
    a=index[ANCHOR]
    universe=(1<<len(orbs))-1
    profiles=defaultdict(int)
    compat=[]
    for i,o in enumerate(orbs):
        profiles[profile(o[0])]|=1<<i
        complement=FULL^o[0];sub=complement
        bad=0
        while sub:
            j=index.get(sub)
            if j is not None:bad|=1<<j
            sub=(sub-1)&complement
        compat.append(universe^bad)
    fixed=[(sum(c for c,b in zip(CYCLES,s) if b),s) for s in itertools.product((0,1),repeat=3) if any(s)]
    fixed=[(m,s) for m,s in fixed if m&ANCHOR]
    fixed.sort(key=lambda q:-q[0].bit_count())
    stats=Counter();answer=None
    def assign(pools,chosen):
        stats["assignment_nodes"]+=1
        if not pools:return chosen
        pool,*rest=sorted(pools,key=int.bit_count)
        while pool:
            bit=pool&-pool;pool^=bit
            i=bit.bit_length()-1
            new=[t&compat[i] for t in rest]
            if all(new):
                found=assign(new,chosen+[i])
                if found:return found
        return None
    def free_jobs(fills,room,k):
        nonlocal answer
        options=[]
        for p,mask in profiles.items():
            if all(any(v and u for v,u in zip(s,p)) for _,s,n in fills):
                options.append((p,mask))
        options.sort(key=lambda t:(sum(t[0]),t[0]))
        def visit(off,left,slots,pools):
            nonlocal answer
            if sum(slots)<4*left:return
            if left==0:
                stats["profiles"]+=1
                stats["last_profile_sizes"]=str([profile(orbs[(b & -b).bit_length()-1][0]) for b in pools])
                stats["last_fixed_types"]=str([(s,n) for _,s,n in fills])
                found=assign(pools,[a])
                if found:
                    answer=[m for i in found for m in orbs[i]]+[m for m,s,n in fills for _ in range(n)]
                return
            for j in range(off,len(options)):
                p,mask=options[j]
                if sum(p)*left>sum(slots):break
                if all(v<=b for v,b in zip(p,slots)):
                    visit(j,left-1,tuple(b-v for v,b in zip(p,slots)),pools+[mask])
                    if answer:return
        visit(0,k-1,room,[])
    def fixed_jobs(j,left,room,fills,k):
        if answer:return
        if time.process_time()-start>cpu:raise TimeoutError
        if left==0:
            stats["fixed_profiles"]+=1
            free_jobs(fills,room,k)
            return
        if j==len(fixed):return
        m,s=fixed[j]
        fixed_jobs(j+1,left,room,fills,k)
        if all(m&m2 for m2,_,_ in fills):
            limit=min([left]+[b for b,v in zip(room,s) if v])
            for n in range(1,limit+1):
                updated=tuple(b-n*v for b,v in zip(room,s))
                if sum(updated)<4*(k-1)+(left-n):break
                fixed_jobs(j+1,left-n,updated,fills+[(m,s,n)],k)
                if answer:return
    status="exhausted"
    try:
        for f in (0,5,10,15,20):
            stats["fixed_total_last"]=f
            fixed_jobs(0,f,(9,11,12),[],(40-f)//5)
            if answer:
                status="witness";break
    except TimeoutError:status="timeout"
    return dict(status=status,cpu_seconds=time.process_time()-start,orbit_choices=len(orbs),stats=stats,memberships=answer)

if __name__=="__main__":
    result=search(float(sys.argv[1]))
    (ROOT/"cyclic-run.json").write_text(json.dumps(result,indent=2))
    print(result)
