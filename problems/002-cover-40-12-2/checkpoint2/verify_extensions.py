"""Independent integer replay of fixed-core and exact-count exclusions. No solver."""
from pathlib import Path
from functools import lru_cache
import json,itertools,sys,time
from collections import Counter
ROOT=Path(__file__).resolve().parent
ALL=(1<<32768)-1
# Bit j represents the entire subset with integer mask j. Construct periodic coordinate tables.
COORD=[((ALL//((1<<(2*(1<<i)))-1))*(((1<<(1<<i))-1)<<(1<<i))) for i in range(15)]
def universe(f):
    raw=bytearray(4096)
    for m in range(32768):
        if f(m):raw[m//8]|=1<<(m%8)
    return int.from_bytes(raw,"little")
BY_RANK=[universe(lambda m,k=k:m.bit_count()>=k) for k in (1,4,5)]
FOUR=BY_RANK[1]^BY_RANK[2]
@lru_cache(None)
def hits(t):
    mask=0
    for j in range(15):
        if t>>j&1:mask|=COORD[j]
    return mask
def members(u):
    while u:
        v=u&-u;yield v.bit_length()-1;u^=v
def minimal(u):
    larger=0
    for j,v in enumerate(COORD):larger|=(u&~v)<<(1<<j)
    return sorted(members(u&~larger),key=lambda m:(m.bit_count(),m))
def check(ok):
    if not ok:raise ValueError("invalid extension proof")
def verify(row,graded):
    core=row["core"];check(len(set(core))==len(core) and all(0<m<32768 and m.bit_count()==4 for m in core))
    check(all((a&b).bit_count()==1 for a,b in itertools.combinations(core,2)))
    domain=ALL
    for m in core:domain&=hits(m)
    stats=Counter()
    def visit(node,pos,banned,domain):
        kind=node[0];stats[kind]+=1
        if kind=="cut":
            cut=node[1];check(0<cut<32767)
            visit(node[2],pos,banned,domain&hits(cut))
            visit(node[3],pos,banned,domain&hits(32767^cut));return
        if kind=="low":
            m=node[1];check(graded and m.bit_count()==4 and m not in banned and m not in pos and m not in core)
            visit(node[2],pos+[m],banned,domain&hits(m))
            visit(node[3],pos,banned|{m},domain);return
        fixed=core*2+pos;need=40-len(fixed);prot=core+pos
        room=[12-sum(bool(m&(1<<i)) for m in fixed) for i in range(15)]
        room.extend(8-sum((m&t).bit_count()-1 for m in fixed) for t in prot)
        if graded:room.append(20)
        def cost(m):
            return [int(bool(m&(1<<i))) for i in range(15)]+[(m&t).bit_count()-1 for t in prot]+([m.bit_count()-4] if graded else [])
        if graded:
            lo=[m for m in members(domain&FOUR) if m not in pos and m not in banned and
                sum((m&t).bit_count()-1 for t in fixed)<=5 and all(a<=b for a,b in zip(cost(m),room))]
            hi=[m for m in minimal(domain&BY_RANK[2]) if all(a<=b for a,b in zip(cost(m),room))]
            pats=lo+hi;bounds=[1]*len(lo)+[12]*len(hi)
            if kind=="few":check(len(lo)+20<need);return
            if kind=="immediate":check(not pats or min(room)<0);return
        else:
            ri=1 if row.get("rank",1)==4 else 0
            pats=[m for m in minimal(domain&BY_RANK[ri]) if all((m&t).bit_count()<=3 for t in core)]
            if kind=="empty":check(not pats);return
            check(kind=="pack");node=node[1];bounds=[12]*len(pats)
        cols=[cost(m) for m in pats]
        if kind=="cert":
            check(graded)
            spare={m:5-sum((m&t).bit_count()-1 for t in fixed) for m in lo}
            for cut in node[1]:
                if cut[0]=="clique":
                    group=cut[1]
                    check(len(set(group))==len(group) and all(m in spare for m in group))
                    for a,b in itertools.combinations(group,2):
                        common=(a&b).bit_count()
                        check(common==0 or common-1>min(spare[a],spare[b]))
                    weights=dict.fromkeys(group,1)
                    room.append(1)
                else:
                    check(cut[0]=="surplus")
                    _,a,neighbors=cut
                    check(a in spare and a not in neighbors and len(set(neighbors))==len(neighbors))
                    check(all(b in spare and (a&b).bit_count()>=2 for b in neighbors))
                    weights={b:(a&b).bit_count()-1 for b in neighbors}
                    rhs=sum(weights.values())
                    check(rhs>spare[a])
                    weights[a]=rhs-spare[a]
                    room.append(rhs)
                for m,col in zip(pats,cols):col.append(weights.get(m,0))
            node=node[2]
        def pack(proof,base,upper):
            tag=proof[0]
            if tag=="branch":
                j,k,left,right=proof[1:]
                check(type(j) is int and type(k) is int and
                      0<=j<len(base) and base[j]<=k<upper[j])
                pack(left,base,upper[:j]+[k]+upper[j+1:]);pack(right,base[:j]+[k+1]+base[j+1:],upper);return
            slack=[v-sum(l*c[i] for l,c in zip(base,cols)) for i,v in enumerate(room)]
            if tag=="over":check(min(slack)<0);return
            check(tag=="dual");d,prices=proof[1:]
            check(len(prices)==len(slack) and type(d)==int and d>0 and all(type(x)==int and x>=0 for x in prices))
            ceiling=d*sum(base)+sum(y*s for y,s in zip(prices,slack))
            for l,u,col in zip(base,upper,cols):
                ceiling+=(u-l)*max(0,d-sum(a*b for a,b in zip(col,prices)))
            check(ceiling<need*d)
        pack(node,[0]*len(pats),bounds)
    visit(row["proof"],[],set(),domain)
    return stats
def main():
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument("files",nargs="*");a=ap.parse_args()
    files=a.files or ["ten.json","nine.json","eight.json","graded-seven.json","graded-strong-six.json","graded-five.json"]
    start=time.process_time();done=0
    for name in files:
        p=ROOT/"extension"/name
        if not p.exists():raise FileNotFoundError(p)
        stats=Counter();ids=[]
        for i,r in enumerate(json.loads(p.read_bytes())):
            if r["proof"]:
                stats+=verify(r,"graded" in name);ids.append(i+1);done+=1
        print(name,ids,dict(stats),flush=True)
    print(done,"certificates,",time.process_time()-start,"CPU seconds")
if __name__=="__main__":main()
