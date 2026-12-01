"""Generate the untrusted five-point reflection certificates checked in Lean.

At a fork, fewer than twelve outputs would force a collision among twelve
chosen expressions. At each leaf, the accumulated collision rows give a
nonzero integer multiple of a forbidden row. The search uses rational span
and, when the constant row enters it, the remaining possible characteristics.
The checker needs only the emitted choices and integer linear combinations.
"""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, gcd, isqrt
from pathlib import Path
from random import Random
import sys
from time import perf_counter


ZERO = (0, 0, 0)
ONE = (1, 0, 0)
X = (0, 1, 0)
Y = (0, 0, 1)
TEMPLATES = {
    "shared": (ZERO, ONE, (3, 0, 0), X, Y),
    "disjoint": (ZERO, ONE, X, (2, 1, 0), Y),
}
MIN_PRIME = 29
SMOOTH = factorial(MIN_PRIME - 1) ** 3


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def double(a):
    return tuple(2 * x for x in a)


@lru_cache(None)
def det(rows):
    if not rows:
        return 1
    return sum(
        (-1) ** i * v * det(tuple(row[:i] + row[i + 1 :] for row in rows[1:]))
        for i, v in enumerate(rows[0])
        if v
    )


@lru_cache(None)
def bases(pos):
    answer = []
    for size in range(1, min(3, len(pos)) + 1):
        for indices in combinations(range(len(pos)), size):
            for cols in combinations(range(3), size):
                matrix = tuple(tuple(pos[i][j] for j in cols) for i in indices)
                if denominator := det(matrix):
                    answer.append((indices, cols, matrix, denominator))
                    break
    return answer


def reduce_row(pos, target, smooth):
    for indices, cols, matrix, denominator in bases(pos):
        restricted = tuple(target[j] for j in cols)
        coeff = tuple(det(matrix[:i] + (restricted,) + matrix[i + 1 :]) for i in range(len(matrix)))
        if any(sum(n * pos[k][j] for n, k in zip(coeff, indices)) != denominator * target[j]
               for j in range(3)):
            continue
        common = gcd(denominator, *coeff)
        factor = abs(denominator) // common
        if smooth and SMOOTH % factor:
            continue
        result = [0] * len(pos)
        for k, n in zip(indices, coeff):
            result[k] = n // common * (1 if denominator > 0 else -1)
        return factor, tuple(result)
    return None


def build(points):
    negative = (ONE,) + tuple(sub(a, b) for a, b in combinations(points, 2))
    negative += tuple(
        sub(sub(double(a), b), c)
        for i, a in enumerate(points)
        for b, c in combinations(points[:i] + points[i + 1 :], 2)
    )
    outputs = tuple(sub(double(a), b) for a, b in permutations(points, 2))
    gaps = {(i, j): sub(outputs[i], outputs[j]) for i, j in combinations(range(20), 2)}

    @lru_cache(None)
    def clash(pos):
        for i, row in enumerate(negative):
            if result := reduce_row(pos, row, True):
                return ("clash", i, *result)
        return None

    def exceptional_residues(pos, factor):
        for p in range(MIN_PRIME, factor + 1):
            if factor % p or any(p % q == 0 for q in range(2, isqrt(p) + 1)):
                continue
            for x, y in product(range(p), repeat=2):
                def value(row, p=p, x=x, y=y):
                    return (row[0] + row[1] * x + row[2] * y) % p
                if not any(map(value, pos)) and all(map(value, negative)):
                    yield value, (p, x, y)

    @lru_cache(None)
    def node(pos=()):
        if last := clash(pos):
            return last
        if len(pos) >= 5:
            raise RuntimeError(("certificate depth", pos))
        if constant := reduce_row(pos, ONE, False):
            residue_models = list(exceptional_residues(pos, constant[0]))
            if not residue_models:
                raise RuntimeError(("no exceptional models and no smooth clash", pos, constant))
            model = [params for _, params in residue_models]
            allowed = {pair for pair, row in gaps.items() if any(value(row) for value, _ in residue_models)}
        else:
            model = None
            allowed = {pair for pair, row in gaps.items() if row != ZERO and not reduce_row(pos, row, False)}
        immediate = {pair for pair in allowed if clash((gaps[pair],) + pos)}
        choices = []
        # Try several deterministic tie breaks before recursing into remaining pairs.
        for seed in range(20):
            rng = Random(seed)
            tie_breaks = [rng.random() for _ in outputs]
            chosen = []
            remaining = set(range(len(outputs)))
            while remaining and len(chosen) < 12:
                i = max(
                    remaining,
                    key=lambda i: (
                        sum(tuple(sorted((i, j))) in immediate for j in chosen),
                        sum(tuple(sorted((i, j))) in allowed for j in remaining),
                        tie_breaks[i],
                    ),
                )
                chosen.append(i)
                remaining = {j for j in remaining if tuple(sorted((i, j))) in allowed}
            if len(chosen) == 12:
                chosen = tuple(sorted(chosen))
                choices.append((sum(pair in immediate for pair in combinations(chosen, 2)), chosen))
        if not choices:
            raise RuntimeError(("no twelve distinct outputs", pos, model))
        _, chosen = max(choices)
        return ("fork", chosen, tuple(node((gaps[pair],) + pos) for pair in combinations(chosen, 2)))

    return negative, outputs, node()


def lean_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def generate(output):
    lines = ["import FiveLinearCertificate", "", "namespace FivePoint.ReflectionData",
             "open FivePoint.LinearCertificate", ""]
    common = {}

    @lru_cache(None)
    def emit(node):
        if node[0] == "clash":
            _, i, factor, coeff = node
            value = f".clash {i} {factor} {lean_list(coeff)}"
        else:
            _, indices, children = node
            value = f".fork {lean_list(indices)} {lean_list(map(emit, children))}"
        if value not in common:
            name = "node" + str(len(common))
            common[value] = name
            lines.append(f"private def {name} : Cert := {value}")
        return common[value]

    def counts(node):
        if node[0] == "clash":
            return 1, 0, 1
        children = [counts(child) for child in node[2]]
        return sum(c[0] for c in children), 1 + sum(c[1] for c in children), 1 + max(c[2] for c in children)

    def row(value):
        return "⟨" + ", ".join(map(str, value)) + "⟩"

    start = perf_counter()
    for name, points in TEMPLATES.items():
        negative, outputs, root = build(points)
        lines.append(f"def {name}Negatives : List Row := {lean_list(map(row, negative))}")
        lines.append(f"def {name}Outputs : List Row := {lean_list(map(row, outputs))}")
        ref = emit(root)
        leaves, forks, fuel = counts(root)
        lines.extend([f"def {name}Certificate : Cert := {ref}", f"def {name}Fuel : Nat := {fuel}", ""])
        print(f"{name}: {leaves=}, {forks=}, {fuel=}, {len(common)=}, {perf_counter()-start:.3f}s", flush=True)
    lines.extend(["end FivePoint.ReflectionData", ""])
    output.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"{output.stat().st_size} bytes", flush=True)


if __name__ == "__main__":
    output = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("formal") / "FiveReflectionData.lean"
    generate(output)
