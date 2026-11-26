"""Extract small forbidden subsets and a single physical reason for each one."""
from collections import Counter
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from argparse import ArgumentParser

def extract(data):
    core = data["core"] * 2
    patterns = data["patterns"]
    nodes = data["nodes"]

    @cache
    def reason(indices):
        rows = core + [patterns[i] for i in sorted(indices)]
        for a,b in combinations(sorted(set(rows)),2):
            if not a & b:
                return ("miss",a,b)
        for a in sorted(set(rows)):
            if sum((a & b).bit_count()-1 for b in rows) > 8:
                return ("charge",a)
        for i in range(15):
            if sum(a >> i & 1 for a in rows) > 12:
                return ("load",i)
        return None

    obstructions = {}
    hints = {}
    def explain(indices):
        key = tuple(sorted(indices))
        if key not in hints:
            small = set(indices)
            for i in key:
                if reason(frozenset(small - {i})):
                    small.remove(i)
            proof = reason(frozenset(small))
            if not proof:
                raise ValueError(f"Valid selection {key}")
            support = tuple(sorted(small))
            obstructions[support] = proof
            hints[key] = support

    def visit(k,chosen,live):
        n = nodes[k]
        kept = set(n["kept"])
        for i in live-kept:
            explain(chosen | {i})
        if n["kind"] == "color":
            for group in n["bins"]:
                for a,b in combinations(group,2):
                    explain(chosen | {a,b})
        elif n["kind"] == "split":
            orbit = {a for a,_ in n["witnesses"]}
            visit(n["no"],chosen,kept-orbit)
            visit(n["yes"],chosen | {n["pick"]},kept-{n["pick"]})

    visit(len(nodes)-1,set(),set(range(len(patterns))))
    print(len(hints),"pruning queries,",len(obstructions),"distinct inclusion-minimal explanations",
          sorted(Counter(map(len,obstructions)).items()))
    return sorted(obstructions.items()),hints

if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    args=parser.parse_args()
    extract(json.loads(args.certificate.read_bytes()))
