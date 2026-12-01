"""Check the published hosts, formal certificates, and printed four-set masks on physical sets."""
from itertools import combinations
from pathlib import Path
import json
import re


# Kreher and Radziszowski, Table II, pp. 239-240 (A is 10).
TABLE_II = """
012345 023458 013578 014569 035679 036789
012346 012368 023578 024569 023489 01247A
012456 013468 024578 012479 013589 02347A
012357 012568 012678 013479 023589 01257A
013467 013568 025678 012579 014589 01457A
023467 014568 045678 013579 012689 02457A
013567 034568 013459 034579 024689 01467A
023567 012378 023459 023679 034689 01358A
014567 012478 012369 014679 025689 02458A
024567 013478 023469 034679 035689 02368A
012458 023478 012569 025679 014789 02468A
"""

# Independent transcription of Table III rather than an assumed complement.
TABLE_III = """
012356 012348 023678 023569 013489 01347A
013456 012358 014678 034569 012589 01357A
023456 013458 024678 012379 024589 02357A
012347 012468 034678 023479 034589 01367A
012457 023468 015678 023579 013689 02367A
013457 023568 035678 014579 023689 02467A
023457 024568 012359 024579 014689 02567A
012367 012578 012459 012679 024789 02358A
012467 014578 012469 013679 034789 01458A
012567 034578 013469 024679 025789 01368A
034567 013678 013569 015679 035789 01468A
"""

def orbit(b):
    return {tuple(sorted((x+i)%13 for x in b)) for i in range(13)}


def canonical(candidates):
    return sorted({min(orbit(b)) for b in candidates})


def mask(b):
    return sum(1<<x for x in b)


def formal_tables(source, label):
    declaration = re.search(
        rf"def table{label}\s*:\s*Certificate\s*:=\s*⟨\s*(\[[0-9,\s]+\])\s*,\s*(\[[0-9,\s]+\])\s*⟩",
        source,
    )
    if declaration is None:
        raise ValueError(f"Cannot read the host and test masks for table {label}.")
    return [json.loads(numbers) for numbers in declaration.groups()]


def printed_masks(source):
    table = re.search(r"\\begin\{array\}\{rrrrrrrrr\}(.*?)\\end\{array\}", source, re.DOTALL)
    if table is None:
        raise ValueError("Cannot read the paper's table of test masks.")
    return list(map(int, re.findall(r"\d+", table.group(1))))


def main():
    problem = Path(__file__).resolve().parents[1]
    lean = (problem / "formal/HostCertificates.lean").read_text(encoding="utf-8")
    manuscript = (problem / "paper/host-parity.tex").read_text(encoding="utf-8")
    points = range(13)
    sixes = list(combinations(points,6))
    cols = canonical(sixes)
    table_two = set(canonical(tuple(int(x,16) for x in s) for s in TABLE_II.split()))
    table_three = set(canonical(tuple(int(x,16) for x in s) for s in TABLE_III.split()))
    assert table_three == set(cols)-table_two
    assert len(table_two)==len(table_three)==66
    for label,host in [('II',table_two),('III',table_three)]:
        host_masks, test_masks = formal_tables(lean, label)
        assert host_masks == sorted(min(mask(t) for t in orbit(b)) for b in host)
        assert len(test_masks) == (17 if label == "II" else 21)
        if label == "II":
            assert printed_masks(manuscript) == test_masks
        assert all(0 <= value < 2**13 and value.bit_count() == 4 for value in test_masks)
        starters = [tuple(p for p in points if (value >> p) & 1) for value in test_masks]
        issued = set().union(*(orbit(q) for q in starters))
        blocks = set().union(*(orbit(b) for b in host))
        assert len(issued) == 13 * len(starters) and len(blocks) == 858
        assert all(sum(q in issued for q in combinations(b,4))%2 == (b in blocks) for b in sixes)
        assert all(sum(tuple(sorted(q+(i,))) in blocks for i in points if i not in q)==4
                   for q in combinations(points,5))
        print(f"Table {label}: {len(starters)} quartet orbits, {len(issued)} quartets, "
              f"{len(sixes)} physical six-set parity checks passed.")


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("This checker requires assertions enabled.")
    main()
