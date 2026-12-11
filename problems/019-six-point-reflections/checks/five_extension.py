"""Independent five-to-six reflection classification over rational gap vectors."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import sys
from time import perf_counter, process_time


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def primitive(a):
    divisor = gcd(*a)
    if not divisor:
        return None
    if next(x for x in a if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in a)


def coeffs(n):
    points = [tuple(int(i < j) for i in range(n - 1)) for j in range(n)]
    off = [tuple(2 * x - y for x, y in zip(a, b)) for a, b in permutations(points, 2)]
    rows = [primitive(sub(a, b)) for a, b in combinations(off, 2)]
    collisions = sorted({r for r in rows if min(r) < 0 < max(r)})
    progression = [tuple(2 * y - x - z for x, y, z in zip(a, b, c))
                   for a, b, c in combinations(points, 3)]
    return off, collisions, progression


def wedge2(a, b):
    return tuple(a[i] * b[j] - a[j] * b[i] for i, j in combinations(range(len(a)), 2))


def wedge3(w, v):
    a, b, c, d, e, f = w
    x, y, z, t = v
    return (a*z - b*y + d*x, a*t - c*y + e*x,
            b*t - c*z + f*x, d*t - e*z + f*y)


def gap_points(gaps):
    pts = [0]
    for g in gaps:
        pts.append(pts[-1] + g)
    return tuple(pts)


def normalized_line(a, b):
    """Parametrize a rank-two gap kernel with first gap fixed to one."""
    for i, j in combinations(range(1, 4), 2):
        det = a[i] * b[j] - a[j] * b[i]
        if not det:
            continue
        k = 6 - i - j
        result = [(1, 0)] * 4
        result[k] = (0, 1)
        result[i] = tuple(Fraction(a[j] * b[s] - a[s] * b[j], det) for s in (0, k))
        result[j] = tuple(Fraction(a[s] * b[i] - a[i] * b[s], det) for s in (0, k))
        return result
    return None


def positive_interval(gap_line):
    """Strict interval where every gap is positive, or None if empty."""
    lower, upper = 0, None
    for constant, slope in gap_line:
        if slope == 0:
            if constant <= 0:
                return None
        elif slope > 0:
            lower = max(lower, -constant / slope)
        else:
            root = -constant / slope
            upper = root if upper is None else min(upper, root)
    return (lower, upper) if upper is None or lower < upper else None


def five_bases():
    off, collisions, forbidden = coeffs(5)
    assert len(collisions) == 45
    assert sum(min(row) < 0 < max(row)
               for row in (primitive(sub(a, b)) for a, b in combinations(off, 2))) == 45
    planes = set()
    rays = set()
    abundant_planes = {}
    rigidification_status = Counter()
    for a, b in combinations(collisions, 2):
        w = primitive(wedge2(a, b))
        if w in planes:
            continue
        planes.add(w)
        size = 5 + len({wedge3(w, row) for row in off})
        if any(not any(wedge3(w, row)) for row in forbidden):
            rigidification_status['forces 3AP'] += 1
            continue
        if size <= 21:
            line = normalized_line(a, b)
            if line and positive_interval(line):
                abundant_planes[w] = (line, size)
            else:
                # A compact obstruction certificate when no positive kernel is possible.
                separators = [a, b] + [tuple(v*x - u*y for x, y in zip(a, b)) for u, v in zip(a, b)]
                assert any(any(row) and (min(row) >= 0 or max(row) <= 0) for row in separators)
                rigidification_status['forces nonpositive gap'] += 1
        else:
            rigidification_status['has at least 17 generic off-diagonal values'] += 1
        for c in collisions:
            p, q, r, s = wedge3(w, c)
            if gaps := primitive((s, -r, q, -p)):
                if min(gaps) > 0:
                    rays.add(gaps)
    abundant_rays = {}
    for gaps in rays:
        if any(dot(row, gaps) == 0 for row in forbidden):
            continue
        size = 5 + len({dot(row, gaps) for row in off})
        if size <= 21:
            abundant_rays[gap_points(gaps)] = size
    assert sum(rigidification_status.values()) + len(abundant_planes) == len(planes)
    return abundant_planes, abundant_rays, rigidification_status


def integer_base_check(diameter):
    result = {}
    for tail in combinations(range(1, diameter + 1), 4):
        if gcd(*tail) > 1:
            continue
        points = (0, *tail)
        off = {2 * x - y for x, y in permutations(points, 2)}
        if len(off) <= 16 and not off.intersection(points):
            result[points] = len(off) + 5
    return result


def extend_rays(rays):
    decisions = Counter()
    winners = set()
    best = 36
    for base, base_size in sorted(rays.items()):
        point_form = tuple((x, 0) for x in base) + ((0, 1),)
        off = {tuple(2 * x - y for x, y in zip(a, b)) for a, b in permutations(point_form, 2)}
        assert len(off) + 6 == base_size + 11 > 26
        candidates = set()
        for (a, p), (b, q) in combinations(off, 2):
            if p != q:
                assert 6 % (p - q) == 0
                candidates.add((b - a) * (6 // (p - q)))
        decisions['candidate base / added point pairs'] += len(candidates)
        for scaled_z in candidates:
            points = tuple(sorted((*[6 * x for x in base], scaled_z)))
            if len(set(points)) != 6:
                continue
            off = {2 * x - y for x, y in permutations(points, 2)}
            if off.intersection(points):
                continue
            size = len(off) + 6
            decisions['3AP-free base / added point pairs'] += 1
            if size < best:
                best = size
                winners.clear()
            if size == best:
                gaps = primitive(tuple(y - x for x, y in zip(points, points[1:])))
                winners.add(gap_points(gaps))
    return decisions, best, sorted(winners)


def pair_witnesses(off, collisions, forbidden):
    """Literal witnesses, with every inference checked again by Lean."""
    units = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    probes = [*units, *product((0, 1), repeat=4), (1, 128, 16384, 2097152)]
    table = []
    for i, a in enumerate(collisions):
        part = []
        for b in collisions[i+1:]:
            w = wedge2(a, b)
            for probe in probes:
                x, y, z, t = wedge3(w, probe)
                normal = (t, -z, y, -x)
                if len({dot(normal, u) for u in off}) >= 17:
                    part.append(('witness', probe, normal))
                    break
            else:
                def sign_clash(j):
                    delta = tuple(a[j]*v - b[j]*u for u, v in zip(a,b))
                    return any(delta) and (min(delta) >= 0 or max(delta) <= 0)

                if (axis := next((j for j in range(4) if sign_clash(j)), None)) is not None:
                    part.append(('sign', axis))
                    continue
                for j, f in enumerate(forbidden):
                    if any(wedge3(w, f)):
                        continue
                    k, l = next((k,l) for k,l in combinations(range(4), 2)
                                if a[k]*b[l] != a[l]*b[k])
                    scale = a[k]*b[l] - a[l]*b[k]
                    ca = f[k]*b[l] - f[l]*b[k]
                    cb = a[k]*f[l] - a[l]*f[k]
                    assert all(scale*z == ca*x+cb*y for x,y,z in zip(a,b,f))
                    part.append(('ap', j, scale, ca, cb))
                    break
                else:
                    raise AssertionError((i, a, b))
        table.append(part)
    return table


def main():
    begin, cpu = perf_counter(), process_time()
    planes, rays, status = five_bases()
    print('qualifying positive 3AP-free rank-two planes:', len(planes))
    print(Counter(size for _, size in planes.values()))
    print('rank-two rigidification status:', status)
    print('qualifying positive primitive 3AP-free rank-three rays:', len(rays))
    print(Counter(rays.values()))
    print('maximum primitive 5-point diameter:', max(pts[-1] for pts in rays))
    assert rays == integer_base_check(27)
    decisions, best, winners = extend_rays(rays)
    print(decisions)
    print('best and primitive equality shapes:', best, winners)
    assert not planes
    assert best == 26
    assert winners == [(0, 1, 3, 7, 9, 12), (0, 1, 4, 6, 9, 10), (0, 2, 3, 7, 8, 10),
                       (0, 2, 5, 6, 9, 11), (0, 3, 5, 9, 11, 12)]
    print(f'wall={perf_counter()-begin:.3f}s cpu={process_time()-cpu:.3f}s')
    if len(sys.argv) > 1:
        lines = ["import Mathlib.Data.Int.Basic", "", "namespace Reflection019", "", "def fiveCatalogue : List (List ℤ) := ["]
        lines.extend("  [" + ", ".join(map(str, pts)) + "]" + ("," if i < len(rays) - 1 else "")
                     for i, pts in enumerate(sorted(rays)))
        lines.extend(["]", "", "end Reflection019", ""])
        Path(sys.argv[1]).write_text("\n".join(lines), encoding="utf-8")
    if len(sys.argv) > 2:
        off, _, forbidden = coeffs(5)
        collision = [sub(a, b) for a, b in combinations(off, 2)
                     if min(sub(a, b)) < 0 < max(sub(a, b))]
        def row(value):
            return "⟨" + ", ".join(str(c) if c >= 0 else f"({c})" for c in value) + "⟩"
        lines = ["import FiveLinear", "", "namespace Reflection019.FiveLinear", ""]
        for name, rows, storage in (("outRows", off, "List Row"),
                                    ("apRows", forbidden, "List Row"),
                                    ("collisionRow", collision, "Fin 45 → Row")):
            prefix = "" if storage.startswith("List") else "!"
            lines.append(f"def {name} : {storage} := {prefix}[")
            lines.extend(f"  {row(r)}{',' if i+1 < len(rows) else ''}" for i, r in enumerate(rows))
            lines.extend(["]", ""])
        lines.extend(["def out (i : Fin 20) : Row := outRows[i.val]!", ""])
        labels = (f"({x}, {y})" for x, y in permutations(range(5), 2))
        lines.append("def offLabel : Fin 20 → Fin 5 × Fin 5 := ![" + ", ".join(labels) + "]")
        lines.extend(["", "end Reflection019.FiveLinear", ""])
        Path(sys.argv[2]).write_text("\n".join(lines), encoding="utf-8")
    if len(sys.argv) > 3:
        def token(x):
            if isinstance(x, tuple):
                return row(x)
            return str(x) if x >= 0 else f"({x})"

        lines = ["import FiveFinite", "", "namespace Reflection019.FiveLinear", ""]
        first_witnesses = []
        probes = [*product((-1,0,1), repeat=4), (1,128,16384,2097152)]
        for a in collision:
            i = next(j for j in range(4) if a[j])
            for probe in probes:
                witness = tuple(a[i]*v - (dot(a, probe) if j == i else 0)
                                for j, v in enumerate(probe))
                if len({dot(witness, r) for r in off}) >= 17:
                    assert dot(witness, a) == 0
                    first_witnesses.append(witness)
                    break
            else:
                raise AssertionError(a)
        lines.append("def firstData : Fin 45 → Row := ![")
        lines.extend(f"  {row(r)}{',' if i+1 < len(first_witnesses) else ''}"
                     for i,r in enumerate(first_witnesses))
        lines.extend(["]", ""])
        for i, part in enumerate(pair_witnesses(off, collision, forbidden)):
            lines.append(f"private def pairData{i} : List PairVote := [")
            for j, (vote, *items) in enumerate(part):
                lines.append("  ." + vote + " " + " ".join(map(token, items))
                             + ("," if j+1 < len(part) else ""))
            lines.extend(["]", ""])
        lines.append("def pairData : Fin 45 → List PairVote := ![" +
                     ", ".join(f"pairData{i}" for i in range(45)) + "]")
        lines.extend(["", "end Reflection019.FiveLinear", ""])
        Path(sys.argv[3]).write_text("\n".join(lines), encoding="utf-8")


if __name__ == '__main__':
    main()
