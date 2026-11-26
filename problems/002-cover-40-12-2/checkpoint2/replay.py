"""Replay all claims about eliminated catalogue rows, with standard Python 3.10+."""
import json
import subprocess
import sys
from functools import reduce
from operator import xor
from pathlib import Path
from collections import Counter
from verify_extensions import verify

ROOT = Path(__file__).resolve().parent

def require(condition, message):
    if not condition:
        raise AssertionError(message)

def invoke(path):
    subprocess.run([sys.executable, "-B", str(ROOT / path)], check=True)

def load(path):
    return json.loads((ROOT / path).read_bytes())

def check_prices(rows):
    for row, (unit, available) in zip(rows, [(6, 100), (2, 34)]):
        core = row["core"]
        _, denominator, prices = row["proof"][1]
        require(denominator == unit, "unexpected ten-core price scale")
        capacities = [12-2*sum(t>>j&1 for t in core) for j in range(15)] + [2]*10
        require(sum(a*b for a,b in zip(prices, capacities)) == available, "price budget")
        minimum = None
        for mask in range(1<<15):
            hits = [(mask & t).bit_count() for t in core]
            if min(hits) < 1 or max(hits) > 3:
                continue
            costs = [mask>>j&1 for j in range(15)] + [h-1 for h in hits]
            price = sum(a*b for a,b in zip(prices,costs))
            minimum = price if minimum is None else min(price, minimum)
        require(minimum == unit and 20*unit > available, "full-mask ten-core check")
        print(f"Ten-core prices: twenty points need {20*unit}, available {available}.",flush=True)

def damage_cut(node):
    if node[0] == "cert":
        first = node[1][0]
        if first[0] == "clique":
            first[1].append(first[1][0])
        else:
            first[2].append(first[1])
        return True
    return node[0] in ("low","cut") and any(damage_cut(child) for child in node[2:])

def reject(row, graded):
    try:
        verify(row, graded)
    except ValueError:
        return
    raise AssertionError("checker accepted a corrupted proof")

def main():
    if not __debug__:
        raise RuntimeError("run without -O; geometry and catalogue checks use assertions")
    invoke("enumeration/check_catalogues.py")
    invoke("affine-audit/check_geometry.py")
    tasks = [
        ("ten", "ten", {1,2}), ("nine", "nine", {1,2}), ("eight", "eight", {1,2}),
        ("seven", "graded-seven", {1,2,3,4,5}), ("six","graded-strong-six",{4}),
        ("five","rank-five",{2}), ("five","graded-five",{2}),
    ]
    for name, experiment, excluded in tasks:
        catalogue = load(f"enumeration/{name}_line_representatives.json")
        rows = load(f"extension/{experiment}.json")
        require([r["core"] for r in rows] == catalogue, f"{name} catalogue mismatch")
        require({i for i,r in enumerate(rows,1) if r["proof"]} == excluded, "missing proof")
        stats = Counter()
        for i in sorted(excluded):
            stats.update(verify(rows[i-1], experiment.startswith("graded")))
        print(experiment, "verified rows", sorted(excluded), dict(stats),flush=True)
        if name == "ten":
            check_prices(rows)
            rows[0]["proof"][1][2] = [0]*25
            reject(rows[0], False)
        if name == "six":
            require(damage_cut(rows[3]["proof"]), "no optional cut exercised")
            reject(rows[3], True)
        if name == "five":
            require(reduce(xor,catalogue[1]) == 0, "parity obstruction")
    require([(961*n*n-23520*n+22049)//22050 for n in range(25,33)] ==
            [1,2,3,5,6,8,9,11], "Gram bound thresholds")
    invoke("bipartite/check_grids.py")
    invoke("low-count/check_population.py")
    print("Both corrupted certificates rejected. All checkpoint checks passed.",flush=True)

if __name__=="__main__":
    main()
