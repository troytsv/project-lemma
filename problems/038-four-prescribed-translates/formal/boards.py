"""Direct comparisons on the original sets. Evaluations provide tests, not proof terms."""
from collections import defaultdict
from itertools import product
import json
import sys

import lean_tools as t


def plus(x, y):
    if isinstance(x, int):
        return x + y
    return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, x[2] + y[2])


def free(a):
    return all(x == y == z or plus(x, z) != plus(y, y) for x, y, z in product(a, repeat=3))


def survivors(s, shifts):
    pairs = defaultdict(list)
    for x, y in product(s, shifts):
        pairs[plus(x, y)].append(x)
    one = {z for z, xs in pairs.items() if len(xs) == 1}
    return len(pairs), one, s - {pairs[z][0] for z in one}


def literal(points, square):
    kind = "Level.Board" if square else "ℤ"
    entries = ",".join(("((%d,%d),%d)" % x if square else str(x)) for x in sorted(points))
    return "(" + ("{" + entries + "}" if points else "∅") + " : Finset " + kind + ")"


def contrasts(prelude):
    cross = {(1,0), (2,0), (0,1), (0,2)}
    face = {(0,0), (0,1), (1,0), (1,1)}
    shifts = {(*x, 0) for x in face}
    good = {(*x, h) for h in [1, 3, 9, 27, 81] for x in cross}
    lines, expected = [], []
    def test(s, t0, square, want, wrong):
        b, one, live = survivors(s, t0)
        t.require(free(s) and free(t0) and live == want, "original inputs or survivors")
        r = live if square else set()
        t.require(survivors(r, t0)[0] == 2*len(r) and r != wrong, "contrast outcome")
        cases = (s, t0, one, live, r, wrong)
        level_board = isinstance(next(iter(s)), tuple)
        lines.append("#eval checkRows " + " ".join(literal(z, level_board) for z in cases)
                     + (" true" if square else " false"))
        expected.append([len(s), b, len(one), len(r), 1, 1, 1, 1, 0])
        return b, len(one), live
    for last, counts, passes in ((face, (24,49,4), (True,True)), ({(0,0)}, (21,44,4), (True,False))):
        s = good | {(*x, 243) for x in last}
        b, u, r = test(s, shifts, True, good, s)
        n = len(s)
        t.require((n, b, u) == counts and (5*u < n, 20*(b-2*n) < n) == passes, "trigger comparison")
    s, d = {0,-1,-9,-90,100}, {0,1,10,100}
    _, _, first = test(s, d, False, {0}, {0})
    t.require(survivors(first, d)[2] == set(), "second pass")
    # At eight shifts a zero singleton count cannot trigger the four-shift conclusion.
    # A cross at height zero and two copies of the shifting square give two disjoint layers.
    active = {(*x, 0) for x in cross}
    doubled = shifts | {(*x, 1) for x in face}
    b, u, kept = test(active, doubled, False, active, active)
    t.require((len(doubled), b, u, len(kept)) == (8, 16, 0, 4), "eight-shift guard")
    return (prelude + "\n".join(lines) + "\n").encode("utf-8"), expected


def run(out, env, boards):
    path = out / "boards"
    path.mkdir()
    for name, info in boards.items():
        args = [sys.executable, "-I", "-B", "-X", "utf8", t.FORMAL / info["path"], *info["args"]]
        text = t.run(args, path, env, path / (name + ".log"))
        rows = text.splitlines()
        if name == "triple":
            t.require(rows[-1].startswith("controls CPU ") and float(rows.pop().split()[-1]) >= 0, name)
        t.require(rows and rows[-1] == info["last"] and len(rows) == info["length"], name)
        print("PASS finite boards", name, rows[-1], flush=True)
