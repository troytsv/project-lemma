"""Independent rank-four elimination using only intersections and local excess."""
import json
from itertools import combinations
from pathlib import Path
from operator import xor
from functools import reduce
from time import process_time

HERE=Path(__file__).resolve().parent
CAT=HERE.parent/"checkpoint2"/"enumeration"
MASKS=[sum(1<<j for j in s) for s in combinations(range(15),4)]

def excludes(core, n, accept=None):
    fixed=core+core
    # Any actual rank-four point meets its other 39 partners, with only five surplus units.
    def compatible(mask, others):
        hits=[(mask & t).bit_count() for t in others]
        return all(hits) and sum(hits)<=len(hits)+5
    candidates=[m for m in MASKS if m not in core and compatible(m,fixed)]
    candidates.sort(key=lambda m:sum((m&t).bit_count() for t in core),reverse=True)
    pair=[[int((a&b).bit_count())-1 for b in candidates] for a in candidates]
    compatible_bits=[sum(1<<j for j,c in enumerate(row) if j!=i and c>=0) for i,row in enumerate(pair)]
    costs=[[int((m&t).bit_count())-1 for t in core] for m in candidates]
    repeats=[sum(1<<j for j,v in enumerate(row) if v>0) for row in pair]
    core_repeats=[sum(1<<j for j,vs in enumerate(costs) if vs[k]) for k in range(len(core))]
    def independent_cover(live):
        # One vertex at most per independent class.
        classes=[]
        while live:
            group=0
            compatible=live
            while compatible:
                v=compatible & -compatible
                compatible &= ~v & ~compatible_bits[v.bit_length()-1]
                group |= v
            classes.append(group)
            live &= ~group
        return classes
    nodes=0
    def visit(live, need, chosen, budgets):
        nonlocal nodes
        nodes+=1
        if need==0:return accept([candidates[i] for i in chosen]) if accept else True
        groups=independent_cover(live)
        if len(groups)<need:return False
        # Either skip the entire first class or choose precisely one of its elements.
        group=min(groups,key=int.bit_count)
        rest=live & ~group
        if len(groups)>need and visit(rest,need,chosen,budgets):return True
        while group:
            v=group & -group;group^=v;i=v.bit_length()-1
            extra=costs[i]+[pair[i][j] for j in chosen]
            budget=[r-e for r,e in zip(budgets,extra)]
            budget.append(5-sum(costs[i])-sum(extra))
            if min(budget)<0:continue
            more=rest & compatible_bits[i]
            for excess,b in zip(core_repeats+[repeats[j] for j in chosen]+[repeats[i]],budget):
                if not b:more &= ~excess
            if visit(more,need-1,chosen+[i],budget):return True
        return False
    excluded=not visit((1<<len(candidates))-1,n-len(fixed),[],[2]*len(core))
    return excluded,nodes

def main():
    for name in ("six","five"):
        catalogue=json.loads((CAT/(name+"_line_representatives.json")).read_bytes())
        for i,core in enumerate(catalogue,1):
            if len(core)==5 and reduce(xor,core)==0:
                assert 40+2*len(core)>8*len(core)
                print(name,i,"parity",flush=True);continue
            start=process_time()
            result,nodes=excludes(core,27)
            print(name,i,result,nodes,process_time()-start,flush=True)
            assert result
if __name__=="__main__":
    main()
