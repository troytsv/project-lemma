"""Independent completeness test for a doubled pair marked in a linear five-core."""
import json
from itertools import combinations, permutations
from pathlib import Path

ROOT=Path(__file__).resolve().parent
def key(c,d):
    # Lexicographically minimal count of columns of each incidence signature,
    # allowing arbitrary permutations within each of the two multiplicity classes.
    def column_code(rows):
        return tuple(sorted(sum(((m>>j)&1)<<i for i,m in enumerate(rows)) for j in range(15)))
    return min(column_code(x+y) for x in permutations(c) for y in permutations(d))

def check():
    catalogue=json.loads((ROOT.parent/"checkpoint2/enumeration/five_line_representatives.json").read_bytes())
    expected=set();cases=[]
    for five in catalogue:
        for two in combinations(five,2):
            marked=[m for m in five if m not in two]
            signature=key(two,marked)
            if signature not in expected:cases.append(dict(core=two,marks=marked))
            expected.add(signature)
    data=json.loads((ROOT/"two-linear.json").read_bytes())
    got={key(g["core"],s) for g in data for s in g["seeds"]}
    assert expected==got
    (ROOT/"two-catalogue.json").write_text(json.dumps(cases))
    print(len(expected),"colored isomorphism classes, independently matched to the five-line catalogue")
if __name__=="__main__":check()
