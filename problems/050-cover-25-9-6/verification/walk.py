"""Check both walk certificates in FinalCover.lean. Python 3.8+."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

PIN = "77deead1f42a56f20313f966139b708df65f0b38e5396adccca414cc3d97cfc0"
COPIES = (("Walks", 3333), ("LocalCost", 7109))


def read_numbers(path):
    with path.open("rb") as source:
        raw = source.read(546555 + 1)
    if sha256(raw).hexdigest() != PIN:
        raise ValueError("expected FinalCover.lean SHA-256 " + PIN)
    lines = raw.split(b"\n")
    prefix = "private def cells : \u2115 := ".encode()
    for name, line in COPIES:
        declaration = lines[line - 1]
        digits = declaration[len(prefix):]
        if not declaration.startswith(prefix) or not digits.isdigit():
            raise ValueError(f"{name} line {line}: expected a decimal literal")
        # Bounded chunks avoid changing Python's decimal conversion limit.
        n = 0
        for i in range(0, len(digits), 9):
            chunk = digits[i:i+9]
            n = n * 10**len(chunk) + int(chunk)
        yield n


def rebuild():
    # Solve the walk bound recurrence with integer square roots.
    r = [[0] * 18 for _ in range(67)]
    for d in range(1, 67):
        for t in range(1, 18):
            r[d][t] = r[d][t-1]
            if t <= d:
                peel = t*(t-1) + 4*(d-t) + r[d-t][t]
                disc = d*d * ((t-2)**2 + 16*(d-1))
                walk = 2 * ((d*(t-2) + isqrt(disc)) // 4)
                bound = min(d*(d-1), peel, walk)
                r[d][t] = max(r[d][t], bound)
    return r


def star(r, d):
    if d < 34:
        return r[d][17]
    rest = r[d-17]
    return max(r[d][16], 272 + 4*(d-17) + max(rest[16], rest[17]-60, 0))


def audit(n, expected):
    r = []
    for d in range(67):
        row = []
        for t in range(18):
            n, b = divmod(n, 4096)
            row.append(b)
        r.append(row)
    if n:
        raise ValueError("bits above the last cell")

    errors = []
    for d, row in enumerate(r):
        for t, b in enumerate(row):
            if b != expected[d][t]:
                errors.append((d, t, f"got {b}, rebuilt {expected[d][t]}"))
            if t == 0:
                continue
            if b % 2:
                errors.append((d, t, "odd"))
            if row[t-1] > b:
                errors.append((d, t, "decrease"))
            if d < t or t*(t-1) + 4*(d-t) + r[d-t][t] <= b:
                continue
            x = b + 2
            if x*x + 2*d*x <= d*(4*d*(d-1) + t*x) or d*t > 2*x + 2*d:
                errors.append((d, t, "neither peel nor walk"))
    return r, errors


def main(path):
    numbers = list(read_numbers(path))
    expected = rebuild()
    clean = [audit(n, expected) for n in numbers]
    for (name, line), (r, errors) in zip(COPIES, clean):
        if errors:
            raise ValueError(f"{name} line {line}: {errors[:5]}")
        if (r[15][11], star(r, 33), star(r, 34)) != (138, 576, 584):
            raise ValueError(f"{name}: control mismatch")
    if numbers[0] != numbers[1]:
        raise ValueError("packed copies differ")

    # Flip just the low bit of cell (15,11) in BOTH packed integers.
    bad = [n ^ (1 << (12 * (18*15 + 11))) for n in numbers]
    if bad[0] != bad[1]:
        raise ValueError("adverse copies must still agree")
    for (name, _), n in zip(COPIES, bad):
        r, errors = audit(n, expected)
        if r[15][11] != 139 or (15, 11, "odd") not in errors:
            raise ValueError(f"{name}: missed the odd-cell mutation")
    print("PASS", PIN)
    print("Walks and LocalCost agree. Each passed 1206 cells, 1139 steps, controls 138 576 584")
    print("Matching 139 copies both rejected for odd (15,11)")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: walk.py PATH_TO_FinalCover.lean")
    try:
        main(Path(sys.argv[1]))
    except (OSError, ValueError) as exc:
        sys.exit(f"FAIL: {exc}")
