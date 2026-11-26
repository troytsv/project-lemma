"""Replay four capacity-12 graph covers and test each one-block deletion."""
from itertools import combinations
from pathlib import Path
import re


def signatures(exceptions):
    return [*exceptions, *(1 << i for i in range(4)
                            for _ in range(10 - sum(bool(m & (1 << i)) for m in exceptions)))]


def main():
    source = Path(__file__).with_name("AnchorWitness.lean").read_text(encoding="utf-8")
    arrays = re.findall(r"#\[([0-9]+(?:, [0-9]+){11})\]", source)
    if len(arrays) != 4:
        raise ValueError("expected four arrays of twelve integer masks")
    for exceptions, array in zip(((7,), (3, 3), (3, 5), (3, 12)), arrays):
        signatures_by_point = signatures(exceptions)
        edges = [(1 << x) + (1 << y) for x, y in combinations(range(38), 2)
                 if not signatures_by_point[x] & signatures_by_point[y]]
        rows = list(map(int, array.split(", ")))
        if any(row.bit_length() > 38 or row.bit_count() != 12 for row in rows):
            raise ValueError(f"invalid row in layout {exceptions}")
        supports = [[i for i, row in enumerate(rows) if row & edge == edge] for edge in edges]
        if not all(supports):
            raise ValueError(f"uncovered edge in layout {exceptions}")
        lost = [supports.count([i]) for i in range(12)]
        if min(lost) == 0:
            raise ValueError(f"deleting row {lost.index(0)} retains a full cover")
        print(f"{exceptions}: {len(edges)} edges covered; each deletion loses {min(lost)}..{max(lost)} edges")


if __name__ == "__main__":
    main()
