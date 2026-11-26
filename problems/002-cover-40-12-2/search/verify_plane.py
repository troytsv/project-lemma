"""Independent standard-library replay: full 13-bit transversal scan and integer inequalities."""
import json,sys,itertools,time
from pathlib import Path
from collections import Counter
from functools import lru_cache
HERE=Path(__file__).resolve().parent
ALL=8191
def require(ok):
    if not ok:raise ValueError("invalid projective-exterior certificate")
@lru_cache(None)
def transversal(conditions):
    # A hitting set is minimal iff deleting any one of its set bits loses a hit.
    keep=[]
    for m in range(1,8192):
        meets=[m&t for t in conditions]
        if 0 in meets:continue
        essential=0
        for z in meets:
            if z&(z-1)==0:essential|=z
        if essential==m:keep.append(m)
    return sorted(keep,key=lambda m:(m.bit_count(),m))
def verify(path):
    data=json.loads(path.read_bytes());lines=data["lines"];cases=data["cases"]
    require(len(lines)==len(set(lines))==13 and all(0<m<=ALL and m.bit_count()==4 for m in lines))
    require(all((a&b).bit_count()==1 for a,b in itertools.combinations(lines,2)))
    require(all(sum(m>>i&1 for m in lines)==4 for i in range(13)))
    # Verify the supplied coordinate permutations, then compute the orbit closures independently.
    maps=[]
    for perm in data["point_permutations"]:
        require(sorted(perm)==list(range(13)))
        inv=[sum(1<<perm[i] for i in range(13) if m>>i&1) for m in lines]
        require(set(inv)==set(lines))
        maps.append([lines.index(z) for z in inv])
    todo=list(map(int,cases));covered=set(todo);stats=Counter()
    while todo:
        m=todo.pop()
        for g in maps:
            z=sum(1<<j for i,j in enumerate(g) if m>>i&1)
            if z not in covered:covered.add(z);todo.append(z)
    require(covered=={m for m in range(8192) if m.bit_count()>=8})
    def packing(node,patterns,lower,upper):
        kind,*args=node;stats[kind]+=1
        room=[12-sum(l for m,l in zip(patterns,lower) if m & 1<<i) for i in range(15)]
        if kind=="cap":
            require(min(room)<0);return
        if kind=="integer":
            j,k,left,right=args
            require(type(j) is int and type(k) is int and
                    0<=j<len(patterns) and lower[j]<=k<upper[j])
            packing(left,patterns,lower,upper[:j]+[k]+upper[j+1:])
            packing(right,patterns,lower[:j]+[k+1]+lower[j+1:],upper);return
        require(kind=="dual")
        d,price=args
        require(type(d)==int and d>0 and len(price)==15 and all(type(v)==int and v>=0 for v in price))
        cost=sum(price[i]*room[i] for i in range(15))
        for m,l,u in zip(patterns,lower,upper):
            covered_price=sum(price[i] for i in range(15) if m&(1<<i))
            cost+=max(0,d-covered_price)*(u-l)
        require(d*sum(lower)+cost<40*d)
    def cross(node,W,U,V):
        kind,*args=node;stats[kind]+=1
        if kind=="separate":
            cut,left,right=args;require(0<cut<ALL)
            cross(left,W,U,tuple(sorted(set(V)|{cut})))
            cross(right,W,tuple(sorted(set(U)|{ALL^cut})),V);return
        require(kind=="packing")
        patterns=list(W)+[m|8192 for m in transversal(U)]+[m|16384 for m in transversal(V)]+[m|24576 for m in transversal(tuple(sorted(W)))]
        packing(args[0],patterns,[1]*len(W)+[0]*(len(patterns)-len(W)),[2]*len(W)+[12]*(len(patterns)-len(W)))
    for mask,proof in cases.items():
        W=tuple(m for j,m in enumerate(lines) if int(mask)&1<<j)
        cross(proof,W,tuple(sorted(W)),tuple(sorted(W)))
    print(len(cases),"representatives;",len(covered),"white-line subsets;",dict(stats))
if __name__=="__main__":
    start=time.process_time()
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"plane-certificate.json")
    print("verifier CPU seconds",time.process_time()-start)
