"""Four prescribed translates, Section 6. Run with no arguments for the examples."""
import argparse
from collections import Counter
from itertools import permutations, product
import json


def recover(moduli, S, T):
    """Coordinates with modulus zero are integers. All returned rows are canonical."""
    if not isinstance(moduli, (list, tuple)) or not moduli or any(
            type(m) is not int or m < 0 for m in moduli):
        raise ValueError("moduli must be a nonempty array of nonnegative integers")

    def reduce_coords(coords):
        return tuple(x % m if m else x for x, m in zip(coords, moduli))

    def add(x, y):
        return reduce_coords(i + j for i, j in zip(x, y))

    def sub(x, y):
        return reduce_coords(i - j for i, j in zip(x, y))

    def validate(name, rows):
        if not isinstance(rows, (list, tuple)):
            raise ValueError(f"{name} must be an array of points")
        points = set()
        for row in rows:
            if (not isinstance(row, (list, tuple)) or len(row) != len(moduli)
                    or any(type(x) is not int for x in row)):
                raise ValueError(f"{name} needs {len(moduli)} integer coordinates per point")
            point = reduce_coords(row)
            if point in points:
                raise ValueError(f"{name} repeats {point} after reduction")
            points.add(point)
        for x, y in permutations(sorted(points), 2):
            z = sub(add(y, y), x)
            if z in points:  # In particular, z may equal x.
                raise ValueError(f"{name} has a progression {x}, {y}, {z}")
        return points

    S, T = validate("S", S), validate("T", T)
    if len(T) < 4:
        raise ValueError("at least four distinct shifts are required")

    def square():
        if len(T) != 4:
            return False
        zero = (0,) * len(moduli)
        for t, u, v in permutations(T, 3):
            a, b = sub(u, t), sub(v, t)  # nonzero and distinct
            if add(a, b) == zero:
                continue
            if add(add(a, a), a) == add(add(b, b), b) == zero:
                if T == {t, u, v, add(u, b)}:
                    return True
        return False

    is_square = square()
    counts = Counter(add(x, t) for x in S for t in T)
    # Compute the unguarded round even off a square to illustrate the counterexample.
    raw = sorted(x for x in S if all(counts[add(x, t)] > 1 for t in T))
    n, B = len(S), len(counts)
    m1 = sum(k == 1 for k in counts.values())
    R = raw if is_square else []
    return dict(n=n, shifts=len(T), B=B, m1=m1, delta=B - 2*n, square=is_square,
                raw=raw, kept=len(R), R=R)


def examples():
    C = [(1, 0), (2, 0), (0, 1), (0, 2)]
    Q = list(product((0, 1), repeat=2))
    D = list(product((1, 2), repeat=2))

    def level(A, h):
        return [(x, y, h) for x, y in A]

    def tower(r, top):
        rows = [x for j in range(r) for x in level(C, 3**j)]
        return [3, 3, 0], rows + level(top, 3**r), level(Q, 0)

    def integers(rows, shifts=(0, 1, 10, 100)):
        return [0], [(x,) for x in rows], [(t,) for t in shifts]

    heights = [0] + [5 * 3**i for i in range(16)]
    crosses = [x for h in heights for x in level(C, h)]
    return {
        "empty": ([3, 3], [], Q),
        "grid": ([3, 3], C, Q),
        "20": tower(4, Q),
        "21": tower(5, [(0, 0)]),
        "24": tower(5, Q),
        "73": ([3, 3, 0], crosses + [(0, 0, 1)] + level(D, 2), level(Q, 0)),
        "integer": integers([-90, -9, -1, 0, 100]),
        "product": ([3]*4, [x+y for x in C for y in C], [x+y for x in Q for y in Q]),
        "fork8": integers([-18, -3, 1, 2, 4, 8, 16, 32], [0, 1, 4, 16]),
        "fork11": integers([-108, -99, -88, -9, -7, 1, 2, 10, 20, 100, 102, 200]),
    }


def table(cases):
    print("case       |T|   n   B  m1  delta  5m1<n  20delta<n  square  |raw|  |R|")
    for name, (m, S, T) in cases.items():
        r = recover(m, S, T)
        n = r["n"]
        first = str(5 * r["m1"] < n) if len(T) == 4 else "-"
        print(f"{name:10} {len(T):3} {n:3} {r['B']:3} {r['m1']:3} {r['delta']:6}"
              f"  {first:>5}  {str(20*r['delta'] < n):>9}  {str(r['square']):>6}"
              f"  {len(r['raw']):5}  {r['kept']:3}")
    m, S, T = cases["integer"]
    step = recover(m, S, T)["raw"]
    print("Integer example without the square test:", step, "then", recover(m, step, T)["raw"])


def unique_keys(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def main():
    cases = examples()
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--case", choices=cases, help="show counts and rows for one example")
    source.add_argument("--file", help="read a JSON object with keys moduli, S, T")
    args = parser.parse_args()
    if args.case:
        result = recover(*cases[args.case])
    elif args.file is not None:
        try:
            with open(args.file, encoding="utf-8-sig") as f:
                board = json.load(f, object_pairs_hook=unique_keys)
            if not isinstance(board, dict) or set(board) != {"moduli", "S", "T"}:
                raise ValueError("expected a JSON object with keys moduli, S, T")
            result = recover(**board)
        except (OSError, ValueError) as error:
            parser.error(str(error))
    else:
        return table(cases)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
