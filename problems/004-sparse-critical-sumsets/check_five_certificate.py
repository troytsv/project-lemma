"""Independently check the emitted data and print the exact tree work count."""

from itertools import combinations
from math import factorial
from pathlib import Path
from time import perf_counter
import re
import sys


def integers(source):
    return tuple(map(int, re.findall(r"-?\d+", source)))


def rows(source):
    entries = re.findall(r"⟨([^⟩]+)⟩", source)
    return tuple(map(integers, entries))


def component(a, b, c, weights):
    return tuple(sum(k * n for k, n in zip(weights, coord)) for coord in zip(a, b, c))


def check(path):
    source = path.read_text(encoding="utf-8")
    definitions = dict(re.findall(r"^(?:private )?def (\w+) : (?:Cert|Nat|List Row) := (.+)$", source, re.M))
    node_pattern = r"^\.(clash|fork) (.*)$"
    factors = set()
    visited = set()

    def visit(ref, pos):
        visited.add(ref)
        action, data = re.fullmatch(node_pattern, definitions[ref]).groups()
        if action == "clash":
            index, factor, *coeff = integers(data)
            assert 0 <= index < len(negative) and factor > 0 and factorial(28) ** 3 % factor == 0
            assert len(coeff) == len(pos)
            target = tuple(factor * entry for entry in negative[index])
            assert all(sum(k * r[j] for k, r in zip(coeff, pos)) == target[j] for j in range(3))
            factors.add(factor)
            return 1, 0, 1
        indices, subnodes = re.fullmatch(r"\[([^]]+)\] \[([^]]+)\]", data).groups()
        indices = integers(indices)
        assert len(indices) == 12 and tuple(sorted(set(indices))) == indices
        assert 0 <= indices[0] < indices[-1] < len(output)
        subnodes = re.findall(r"node\d+", subnodes)
        assert len(subnodes) == 66
        children = [
            visit(child, (tuple(a - b for a, b in zip(output[i], output[j])), *pos))
            for child, (i, j) in zip(subnodes, combinations(indices, 2), strict=True)
        ]
        return sum(c[0] for c in children), 1 + sum(c[1] for c in children), 1 + max(c[2] for c in children)

    zero, one = (0, 0, 0), (1, 0, 0)
    for label, points in [
        ("shared", (zero, one, (3, 0, 0), (0, 1, 0), (0, 0, 1))),
        ("disjoint", (zero, one, (0, 1, 0), (2, 1, 0), (0, 0, 1))),
    ]:
        negative = rows(definitions[label + "Negatives"])
        output = rows(definitions[label + "Outputs"])
        expected_neg = [one]
        expected_neg.extend(component(points[i], points[j], zero, (1, -1, 0))
                            for i in range(5) for j in range(i + 1, 5))
        expected_neg.extend(component(points[i], points[j], points[k], (2, -1, -1))
                            for i in range(5) for j in range(5) for k in range(j + 1, 5)
                            if i != j and i != k)
        expected_out = [component(points[i], points[j], zero, (2, -1, 0))
                        for i in range(5) for j in range(5) if i != j]
        assert tuple(expected_neg) == negative and tuple(expected_out) == output
        leaves, forks, depth = visit(definitions[label + "Certificate"], ())
        assert depth == int(definitions[label + "Fuel"])
        print(f"{label}: {leaves=}, {forks=}, {depth=}")
    print(f"unique nodes: {len(visited)}, factors: {sorted(factors)}")


if __name__ == "__main__":
    start = perf_counter()
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("formal") / "FiveReflectionData.lean"
    check(path)
    print(f"verified in {perf_counter() - start:.3f}s")
