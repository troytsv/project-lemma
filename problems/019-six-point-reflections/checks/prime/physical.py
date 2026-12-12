"""Compare an independent direct search with all saved finite data and the typed Lean lists."""
import ast
from itertools import permutations, product
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FORMAL = HERE.parents[1] / "formal"
if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def compare(data, inventory):
    result = subprocess.run(
        [sys.executable, "-B", str(HERE / "compare_packets.py"), str(data), str(inventory)],
        capture_output=True, text=True,
    )
    return result.returncode, json.loads(result.stdout)


def search():
    result = subprocess.run(["node", str(HERE / "triples.js")], check=True, capture_output=True)
    inventory = HERE / "inventory.json"
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "direct.json"
        path.write_bytes(result.stdout)
        status, direct = compare(path, inventory)
        assert status == 0 and direct["matched"]
        assert direct["primeCount"] == 53 and direct["comparedOrbits"] == 430
        assert direct["comparedWinners"] == 182 and direct["comparedPhysicalSets"] == 2665917

        altered = json.loads(inventory.read_bytes())
        prime = next(row for row in altered["primes"] if row["p"] == 29)
        prime["packet"][0]["size"] += 1
        changed = Path(tmp) / "altered-inventory.json"
        changed.write_text(json.dumps(altered), encoding="utf8")
        status, report = compare(path, changed)
        assert status == 1 and not report["matched"]
        assert [(r["p"], r["field"]) for r in report["differences"]] == [(29, "packet")]

    rows = json.loads(result.stdout)["rows"]
    assert [r["p"] for r in rows] == [p for p in range(2, 242) if all(p % d for d in range(2, p))]
    return rows


def lean_winners():
    text=(FORMAL/"Reps019.lean").read_text(encoding="utf8")
    stable=ast.literal_eval(text.split('def four : List (List ℕ) :=')[1].split('/--')[0].strip())
    assert len(stable)==4
    cases=text.split("def reps : ℕ → List (List ℕ)")[1].split("| _ => four")[0]
    winners={}
    for case in cases.split("|")[1:]:
        p,body=case.split("=>")
        extra="four ++" in body
        winners[int(p)]=(stable if extra else []) + ast.literal_eval(body.replace("four ++","").strip())
    small=(FORMAL/"CompleteProof.lean").read_text(encoding="utf8").split("def winners ")[1].split("else reps q")[0]
    for p,sets in re.findall(r"q = (19|23) then (\[\[.*?\]\])",small):
        winners[int(p)]=ast.literal_eval(sets)
    assert sorted(winners)==[19,23,29,31,37,41,43,47,53,59,61,67]
    assert sum(map(len,winners.values()))==46
    for p,sets in json.loads((HERE/"reps.json").read_bytes()).items():
        assert sets==winners.get(int(p),stable)
    return winners,stable


def physical(points,p,score):
    assert len(set(points))==len(points)==6 and 0<=min(points)<=max(points)<p
    assert all(a==b or (2*b-a)%p not in points for a,b in product(points,repeat=2))
    assert len({(2*a-b)%p for a,b in product(points,repeat=2)})==score
    normalized=[tuple(sorted((x-a)*pow(b-a,-1,p)%p for x in points)) for a,b in permutations(points,2)]
    key=min(normalized)
    stabilizer=normalized.count(key)
    return key, (stabilizer,p*(p-1)//stabilizer)


def prose_checks(winners,stable):
    # Verify modular identifications in two exceptional minimizing classes.
    for p,xs,integer_size,lost,example in [
        (47,[0,1,3,4,10,28],30,5,{5,52}), (67,[0,1,3,21,26,36],32,6,{2,69})]:
        assert xs in winners[p]
        vals={2*a-b for a,b in product(xs,repeat=2)}
        assert len(vals)==integer_size
        groups=[{x for x in vals if x%p==r} for r in range(p)]
        assert [len(g) for g in groups if len(g)>1]==[2]*lost and example in groups


def table(rows):
    winners,stable=lean_winners()
    prose_checks(winners,stable)
    lines=["# Every exceptional prime","",
        "For each prime below 71, the table lists every minimizing affine class of progression-free six-element subsets. "
        "A row gives one representative. Translations and arbitrary nonzero dilations are allowed. "
        "The score counts the distinct values of 2a − b over all ordered pairs, including a = b.","",
        "There is no admissible set at 2, 3, 5, 7, 11, 13 or 17. "
        "The remaining 12 primes below 71 contribute 46 rows. "
        "At 53, 59, 61 and 67 the first four rows are the stable classes I–IV in order.","",
        "Lean proves the minimum and the full list of classes. "
        "The last two columns are independent computational checks for these small primes. "
        "They count affine maps fixing the set and distinct subsets in its orbit, respectively.","",
        "| Prime | Class | Minimum | Representative | Fixing maps | Subsets |",
        "| ---: | ---: | ---: | :--- | ---: | ---: |"]
    for r in rows:
        p,m=r['p'],r['minimum']
        if p<19:
            assert m is None and not r['equality']
            continue
        source=winners.get(p,stable)
        expected={tuple(x['key']):(x['stabilizer'],x['mass']) for x in r['equality']}
        assert len(expected)==len(r['equality'])==len(source)
        seen={}
        for i,xs in enumerate(source,1):
            k,(s,count)=physical(xs,p,m)
            assert k not in seen
            seen[k]=(s,count)
            if p<71:
                label="{"+", ".join(map(str,xs))+"}"
                lines.append(f"| {p} | {i} | {m} | {label} | {s} | {count:,} |")
        assert seen==expected
        if p>=71:
            assert m==26 and [s for s,_ in seen.values()]==[1,2,2,2]
            assert sum(c for _,c in seen.values())==5*p*(p-1)//2
    return "\n".join(lines)+"\n"


def main():
    generated=table(search())
    assert (HERE/"EXCEPTIONS.md").read_text(encoding="utf8")==generated
    print("Matched 53 primes, 430 affine classes through score 26, 182 minimizing classes and all 46 exceptional rows.")
