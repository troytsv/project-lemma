"""Verify receipt coverage and the explicit positive control, without running a search."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def records(name):
    return [json.loads(line) for line in (ROOT / name).read_text(encoding="utf-8-sig").splitlines()]

def check():
    for name, count, key, expected in [
        ("four-completions.jsonl", 3, "row", 11508),
        ("three-independent.jsonl", 4, "catalogueRow", 9528),
        ("two-independent.jsonl", 9, "case", 6574),
    ]:
        rows = records(name)
        assert sorted(row[key] for row in rows) == list(range(1, count + 1))
        searches = [r for r in rows if "nodes" in r]
        assert all(r["nodes"] > 0 and r["highTests"] == 0 and r.get("found") is None for r in searches)
        assert sum(r["lowSets"] for r in searches) == expected
        if key == "catalogueRow":
            assert sum(r["cases"] for r in rows) == 40
        if key == "case":
            cases = json.loads((ROOT / "two-catalogue.json").read_bytes())
            for row, case in zip(rows, cases):
                parity = 0
                for mask in case["core"] + case["marks"]:
                    parity ^= mask
                assert (parity == 0) == (row.get("reason") == "five-type parity")
    lows = records("positive-control.jsonl")[0]["found"]
    assert len(lows) == 20 and all(0 < m < 2**15 and m.bit_count() == 4 for m in lows)
    assert sorted(Counter(lows).values()) == [1]*12 + [2]*4
    assert all(a & b for a, b in combinations(lows, 2))
    assert all(sum((m & t).bit_count() - 1 for t in lows) <= 8 for m in lows)
    types = set(lows)
    degrees = [sum(1 for m in lows if m & (1 << i)) for i in range(15)]
    violations = []
    for a in types:
        matches = [b for b in types if (a & b).bit_count() == 3]
        if len(matches) > 1:
            violations.append("a type has two triple-overlap partners")
        for b in matches:
            u, v = a & ~b, b & ~a
            cap = 2 if lows.count(a) == 2 or lows.count(b) == 2 else 4
            if max(degrees[u.bit_length()-1], degrees[v.bit_length()-1]) > cap:
                violations.append("an exceptional block exceeds its low capacity")
            if any(t & u and t & v for t in types):
                violations.append("one low belongs to both exceptional blocks")
    assert violations or max(degrees) > 12
    print("All receipt IDs, totals and parity branches agree.")
    print("Twenty-row positive control passes the weak tests and fails the final low tests.")
    print(*sorted(set(violations)), sep="\n")

if __name__ == "__main__":
    check()
