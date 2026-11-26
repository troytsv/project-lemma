"""Generate untrusted coordinate and row permutations for Lean to check."""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from time import process_time
import json

FORMAL = Path(__file__).resolve().parent
CHECKPOINT = FORMAL.parent / "checkpoint2" / "enumeration"
NAMES = {5: "five", 6: "six", 7: "seven", 8: "eight", 9: "nine"}


def columns(masks):
    return tuple(sum(((mask >> c) & 1) << i for i, mask in enumerate(masks))
                 for c in range(15))


def row_labels(masks, signatures):
    return tuple(tuple(sorted(signatures[c].bit_count() for c in range(15) if mask >> c & 1))
                 for mask in masks)


def relabel(left, right):
    source, target = columns(left), columns(right)
    left_labels, right_labels = row_labels(left, source), row_labels(right, target)
    if Counter(left_labels) != Counter(right_labels):
        return None
    cells = defaultdict(list)
    for c, signature in enumerate(target):
        cells[signature].append(c)

    def extend(rows, used, signatures):
        i = len(rows)
        if i == len(left):
            buckets = {signature: iter(coords) for signature, coords in cells.items()}
            return rows, [next(buckets[signature]) for signature in signatures]
        for j, label in enumerate(right_labels):
            bit = 1 << j
            if label != left_labels[i] or used & bit:
                continue
            active = used | bit
            mapped = tuple(s | (((f >> i) & 1) << j) for s, f in zip(signatures, source))
            if Counter(mapped) != Counter(f & active for f in target):
                continue
            answer = extend((*rows, j), active, mapped)
            if answer is not None:
                return answer
        return None

    return extend((), 0, (0,) * 15)


def vector(values):
    return "![" + ",".join(map(str, values)) + "]"


def write_step(n, previous, following):
    stage = NAMES[n + 1]
    prev = "FiveOrbit.representatives" if n == 5 else f"{NAMES[n]}Representatives"
    prev_file = "FiveOrbitTransport" if n == 5 else f"CoreExtend{n}"
    lines = [
        "import CoreExtend", f"import {prev_file}", "",
        "/-! Generated witnesses. Lean checks every extension and every permutation. -/",
        "namespace CoverForty.CoreExtend", "",
        f"def {stage}Representatives : List (Masks {n+1}) :=",
        "  [" + ", ".join(map(vector, following)) + "]", "",
        f"private def table : Table {n} := {prev}.zip [",
    ]
    counts = []
    masks = [sum(1 << c for c in cols) for cols in combinations(range(15), 4)]
    for source in previous:
        extra_witnesses = []
        for extra in masks:
            if not all((extra & mask).bit_count() == 1 for mask in source):
                continue
            for target, rep in enumerate(following):
                bijections = relabel([*source, extra], rep)
                if bijections is not None:
                    rows, coords = bijections
                    extra_witnesses.append(f"⟨{extra},{target},{vector(rows)},{vector(coords)}⟩")
                    break
            else:
                raise ValueError(f"no isomorphism for {source} + {extra}")
        counts.append(len(extra_witnesses))
        lines.append("  [" + ",\n   ".join(extra_witnesses) + "],")
    lines[-1] = lines[-1].removesuffix(",") + "]"
    lines += ["", f"private theorem inputs : table.map Prod.fst = {prev} := by decide +kernel",
              "", "set_option maxHeartbeats 0 in", "set_option maxRecDepth 100000 in",
              f"private theorem checked : validTable {stage}Representatives table := by decide +kernel", ""]
    if n == 5:
        lines += [
            "theorem five_complete : complete FiveOrbit.representatives := by",
            "  intro L size linear",
            "  obtain ⟨σ,_,R,mem,τ,rows⟩ := FiveOrbit.five_lines_normalize L size linear",
            "  exact ⟨R,mem,σ,τ,rows⟩", "",
        ]
    lines += [
        f"theorem {stage}_complete : complete {stage}Representatives :=",
        f"  extend_complete {NAMES[n]}_complete inputs checked", "",
        f"#print axioms {stage}_complete", "", "end CoverForty.CoreExtend",
    ]
    (FORMAL / f"CoreExtend{n+1}.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"{n} -> {n+1}: {len(previous)} sources, {sum(counts)} extensions, {counts}")


def main():
    start = process_time()
    marked = json.loads((FORMAL.parent / "checkpoint4" / "two-catalogue.json").read_text())
    previous = [entry["core"] + entry["marks"] for entry in marked]
    for n in range(5, 9):
        following = json.loads((CHECKPOINT / f"{NAMES[n+1]}_line_representatives.json").read_text())
        write_step(n, previous, following)
        previous = following
    print(f"CPU {process_time() - start:.3f} s")


if __name__ == "__main__":
    main()
