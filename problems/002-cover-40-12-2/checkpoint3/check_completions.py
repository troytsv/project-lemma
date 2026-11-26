"""Check every possible rank-five residual point for each returned 20-low support."""
import json
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
def check(row):
    low=row["core"]*2+row["singles"]
    assert len(low)==20 and len(set(row["singles"]))==len(row["singles"])
    assert all((a&b) for a,b in combinations(low,2))
    # Including the point itself, its four capacity-twelve blocks have eight
    # excess memberships across all forty points.
    rooms={t:8-sum((m&t).bit_count()-1 for m in low) for t in set(low)}
    assert min(rooms.values())>=0
    coords=[12-sum(m>>i&1 for m in low) for i in range(15)]
    eligible=[]
    for labels in combinations(range(15),5):
        m=sum(1<<i for i in labels)
        if all(1<=(m&t).bit_count()<=1+r for t,r in rooms.items()):
            eligible.append(m)
    # A coordinate still needing points must occur in at least one admissible type.
    missing=[i for i,c in enumerate(coords) if c and not any(m>>i&1 for m in eligible)]
    print("six-core",row["idx"],"remaining masks",len(eligible),"unfillable coordinates",missing)
    return len(eligible),missing

if __name__=="__main__":
    for row in json.loads((ROOT/"low-20.json").read_bytes()):
        if row["singles"] is not None:
            check(row)
