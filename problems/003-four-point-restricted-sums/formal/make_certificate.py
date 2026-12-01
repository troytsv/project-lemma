"""Build a linear-relation certificate for the four-point reflection bound.

The choices of branches and linear combinations are untrusted. Lean checks
the resulting tree. All row vectors act on the ordered four input residues.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial, gcd
from pathlib import Path
import json
import time

POINTS = [tuple(int(i == j) for j in range(4)) for i in range(4)]


def sub(a, b):
    return tuple(i-j for i, j in zip(a, b))


def double(v):
    return tuple(2*i for i in v)


OUTPUTS = [sub(double(POINTS[i]), POINTS[j]) for i, j in permutations(range(4), 2)]
NEGATIVE = [sub(POINTS[i], POINTS[j]) for i, j in combinations(range(4), 2)]
NEGATIVE += [sub(sub(double(POINTS[i]), POINTS[j]), POINTS[k])
             for i in range(4) for j, k in combinations([t for t in range(4) if t != i], 2)]
PAIRS = list(combinations(range(12), 2))
GAPS = {(i, j): sub(OUTPUTS[i], OUTPUTS[j]) for i, j in PAIRS}


@lru_cache(None)
def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * value * det(tuple(row[:i] + row[i+1:] for row in rows[1:]))
               for i, value in enumerate(rows[0]) if value)


@lru_cache(None)
def bases(pos):
    # All rows sum to zero, so the first three entries determine the fourth.
    result = []
    for size in range(1, min(3, len(pos))+1):
        for indexes in combinations(range(len(pos)), size):
            for cols in combinations(range(3), size):
                matrix = tuple(tuple(pos[k][j] for j in cols) for k in indexes)
                determinant = det(matrix)
                if determinant:
                    result.append((indexes, cols, matrix, determinant))
                    break
    return result


@lru_cache(None)
def reduction(pos, target, smooth):
    for indexes, cols, matrix, denominator in bases(pos):
        coord = tuple(target[j] for j in cols)
        coeff = [det(matrix[:i] + (coord,) + matrix[i+1:]) for i in range(len(matrix))]
        if any(sum(n*pos[k][j] for n,k in zip(coeff,indexes)) != denominator*target[j] for j in range(4)):
            continue
        common = gcd(denominator, *coeff)
        d = denominator // common
        if smooth and factorial(16)**3 % abs(d):
            continue
        values = [0]*len(pos)
        for k,n in zip(indexes,coeff):
            values[k] = n//common * (1 if d>0 else -1)
        return abs(d), values
    return None


@lru_cache(None)
def clash(pos):
    for i, row in enumerate(NEGATIVE):
        answer = reduction(pos, row, True)
        if answer:
            return ("clash", i, *answer)
    return None


def rank_three_model(pos):
    """A residual characteristic may survive a rational rank-three reduction."""
    det3 = next(abs(d) for indexes, _, _, d in bases(pos) if len(indexes)==3)
    for p in range(17, det3+1):
        if det3%p or any(p%q == 0 for q in range(2, int(p**.5)+1)):
            continue
        for c, d in permutations(range(2, p), 2):
            def value(row):
                return (row[1] + row[2]*c + row[3]*d) % p
            if not any(map(value,pos)) and all(map(value,NEGATIVE)):
                return value, p, c, d
    raise ValueError(("No modular witness or smooth clash",pos,det3))


def build(pos=()):
    end = clash(pos)
    if end:
        return end
    if len(pos)>5:
        raise RuntimeError(("Unexpected branch depth",pos))
    rank = max((len(i) for i,_,_,_ in bases(pos)), default=0)
    if rank == 3:
        value, _, _, _ = rank_three_model(pos)
        distinct = {pair for pair,row in GAPS.items() if value(row)}
    else:
        distinct = {pair for pair,row in GAPS.items() if not reduction(pos,row,False)}
    immediate = {pair for pair in distinct if clash((GAPS[pair],)+pos)}
    choices = [(sum(pair in immediate for pair in combinations(ids,2)),ids)
               for ids in combinations(range(12),8)
               if all(pair in distinct for pair in combinations(ids,2))]
    if not choices:
        raise ValueError(("No eight distinct model outputs",pos))
    _, ids = max(choices)
    children = [build((GAPS[pair],)+pos) for pair in combinations(ids,2)]
    return "fork", ids, children


def lean_list(items):
    return "[" + ",".join(map(str, items)) + "]"


def emit(tree):
    common = {}
    definitions = []
    def visit(t):
        if t[0]=="clash":
            _, i, d, c = t
            value = f".clash {i} {d} {lean_list(c)}"
        else:
            _, ids, children = t
            refs = [visit(child) for child in children]
            value = f".fork {lean_list(ids)} {lean_list(refs)}"
        if value not in common:
            name = "node" + str(len(common))
            common[value] = name
            definitions.append(f"private def {name} : Cert := {value}")
        return common[value]
    final = visit(tree)
    def row(r):
        return "⟨" + ",".join(map(str,r)) + "⟩"
    return "\n".join(["import LinearCertificate", "", "namespace FourPointRestrictedSums.ReflectionProof",
                      "open FourPointRestrictedSums.LinearCertificate", "",
                      "def negatives : List Row := "+lean_list(map(row,NEGATIVE)),
                      "def outputs : List Row := "+lean_list(map(row,OUTPUTS)), "",
                      *definitions, "", "def certificate : Cert := "+final,
                      "end FourPointRestrictedSums.ReflectionProof",""])


def stats(t):
    if t[0]=="clash":
        return 1,0,1
    parts = list(map(stats,t[2]))
    return sum(v[0] for v in parts), 1+sum(v[1] for v in parts), 1+max(v[2] for v in parts)


if __name__ == "__main__":
    start=time.process_time()
    tree=build()
    output=Path(__file__).with_name("ReflectionData.lean")
    output.write_text(emit(tree),encoding="utf8")
    leaves, forks, depth=stats(tree)
    print(json.dumps(dict(clashes=leaves, forks=forks, fuel=depth, bytes=output.stat().st_size,
                          cpu_seconds=round(time.process_time()-start,3))))
