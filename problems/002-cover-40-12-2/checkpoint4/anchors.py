"""Choose clean singles up to permutations of blocks preserving a marked core."""
from collections import defaultdict
from itertools import combinations,permutations
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"checkpoint3"))
from low_search import cores_for

def aligned(core,chosen):
    # All possible row relabelings of the doubled patterns. Fixed earlier
    # singletons retain their order. Equal column signatures may be permuted freely.
    rows=core+chosen
    sig=[sum(1<<k for k,r in enumerate(rows) if r>>i&1) for i in range(15)]
    original=sorted(sig)
    def signature(i,pi):
        return (sig[i] & ~((1<<len(core))-1)) + sum(((sig[i]>>j)&1)<<pi[j] for j in range(len(core)))
    maps=[]
    for pi in permutations(range(len(core))):
        image=[signature(i,pi) for i in range(15)]
        if sorted(image)==original:maps.append(image)
    return maps

def orbit_groups(core,chosen,masks):
    maps=aligned(core,chosen)
    groups=defaultdict(list)
    for mask in masks:
        bits=[i for i in range(15) if mask>>i&1]
        key=min(tuple(sorted(image[i] for i in bits)) for image in maps)
        groups[key].append(mask)
    return list(groups.values())

def seeds(core,depth,marked=()):
    clean=[m for m in range(32768) if m.bit_count()==4 and m not in core and
           all((m&t).bit_count()==1 for t in core)]
    def rec(chosen,allowed):
        if len(chosen)==depth:
            yield chosen;return
        valid=[m for m in allowed if m not in chosen and all(m&t for t in chosen) and
               sum((m&t).bit_count()-1 for t in chosen)<=5]
        # The first occupied orbit has a representative in a relabeled cover.
        # Removing preceding entire orbits preserves symmetry for later choices.
        keep=set(valid)
        for orbit in orbit_groups(core,chosen,valid):
            m=orbit[0]
            yield from rec(chosen+[m],sorted(keep-{m}))
            keep.difference_update(orbit)
    yield from rec(list(marked),clean)

if __name__=="__main__":
    def save(name,groups):
        (ROOT/name).write_text(json.dumps(groups))
        print(name,[len(g["seeds"]) for g in groups])
    save("anchors.json",[dict(core=c,seeds=list(seeds(c,2))) for c in cores_for("four")])
    three=[[15,113,897],[27,101,390]]
    save("three-anchors.json",[dict(core=c,seeds=list(seeds(c,3))) for c in three])
    c=[15,113]
    linear=[r for r in seeds(c,3) if all((a&b).bit_count()==1 for a,b in combinations(r,2))]
    save("two-linear.json",[dict(core=c,seeds=linear)])
    partners=[m for m in range(32768) if m.bit_count()==4 and
              sorted((m&t).bit_count() for t in c)==[1,3]]
    marked=[s for g in orbit_groups(c,[],partners) for s in seeds(c,4,[g[0]])
            if all(sum((a&b).bit_count()-1 for b in c*2+s if b!=a)<=5 for a in s)]
    save("two-anchors.json",[dict(core=c,seeds=marked)])
