"""Independently enumerate low supports; inspect triangle partners and high completions at leaves."""
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor
from time import process_time
import json
from verify_population import CAT,excludes

FIVES=[sum(1<<j for j in coords) for coords in combinations(range(15),5)]
def can_extend(core,singles,whole):
    counts=Counter(core*2+singles)
    types=list(counts)
    low=list(counts.elements())
    coordinate=[sum(m>>i&1 for m in low) for i in range(15)]
    if max(coordinate)>12:return False
    for a in types:
        partners=[b for b in types if (a&b).bit_count()==3]
        if len(partners)>1:return False
        for b in partners:
            i,j=(a&~b).bit_length()-1,(b&~a).bit_length()-1
            limit=2 if counts[a]==2 or counts[b]==2 else 4
            if max(coordinate[i],coordinate[j])>limit:return False
            if any(t>>i&1 and t>>j&1 for t in types):return False
    if not whole:return True
    # All low points are known and the remaining twenty have exactly five memberships each.
    remaining={t:8-sum((t&m).bit_count()-1 for m in low) for t in types}
    possible=[m for m in FIVES if all(0<(m&t).bit_count()<=1+e for t,e in remaining.items())
              and all(coordinate[i]<12 for i in range(15) if m>>i&1)]
    if not possible:return False
    for t,e in remaining.items():
        if e>0 and max((m&t).bit_count() for m in possible)<2:return False
    for i in range(15):
        vals={m>>i&1 for m in possible}
        if 12-coordinate[i] < 20*min(vals) or 12-coordinate[i] > 20*max(vals):return False
    return True

def run():
    # Positive control: the relaxed model admits twenty low points for all
    # three surviving six-cores, before testing the high points.
    examples=json.loads((CAT.parents[1]/"checkpoint3"/"low-20.json").read_bytes())
    positive=[r for r in examples if len(r["core"])==6 and r["status"]=="support"]
    assert {r["idx"] for r in positive}=={1,2,3}
    for row in positive:
        assert can_extend(row["core"],row["singles"],False)
        assert not can_extend(row["core"],row["singles"],True)
    for name in ("five","six"):
        cores=json.loads((CAT/(name+"_line_representatives.json")).read_bytes())
        for i,c in enumerate(cores,1):
            if name=="five" and reduce(xor,c)==0:
                assert 8*5<40+2*10
                print(name,i,"odd parity",flush=True);continue
            if name=="six" and i==4:
                print(name,i,"prior graded certificate",flush=True);continue
            for n in (21,20):
                leaves=[0]
                def accept(rows):
                    leaves[0]+=1
                    return can_extend(c,rows,n==20)
                start=process_time()
                excluded,nodes=excludes(c,n,accept)
                print(name,i,n,excluded,nodes,leaves[0],process_time()-start,flush=True)
                assert excluded
if __name__=="__main__":run()
