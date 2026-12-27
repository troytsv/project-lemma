"""Check four square-board examples. Run python3 squarecheck.py [squares.txt].

Each ASCII line gives r, P or C, zero-based row, column and a jump word.
Digit 4a+2b+c gives row and column changes (-1)^b(r+a), (-1)^c(r+1-a).
The start counts once. A cycle's closing jump is implicit.
"""

from collections import Counter
from itertools import product
from pathlib import Path
import sys


LENGTHS = {(3, "P"): 78, (3, "C"): 76, (4, "P"): 123, (4, "C"): 120}


def require(test, message):
    if not test:
        raise ValueError(message)


def read_walk(line):
    r, kind, row, col, word = line.split()
    require(all(s.isdecimal() for s in (r, row, col)), "bad unsigned integer")
    r, y, x = map(int, (r, row, col))
    require((r, kind) in LENGTHS, "unexpected example")
    walk = [(y, x)]
    for digit in word:
        require(digit in "01234567", "bad digit")
        a, bits = divmod(int(digit), 4)
        b, c = divmod(bits, 2)
        y += (-1)**b * (r+a)
        x += (-1)**c * (r+1-a)
        walk.append((y, x))
    return (r, kind), walk


def physical(r, cycle, walk):
    def step(u, v):
        return sorted(abs(x-y) for x, y in zip(u, v)) == [r, r+1]

    require(all(0 <= x <= 3*r for p in walk for x in p), "off board")
    require(all(step(u, v) for u, v in zip(walk, walk[1:])), "illegal jump")
    if cycle:
        require(step(walk[-1], walk[0]), "illegal closure")
    require(len(set(walk)) == len(walk), "repeated square")


def check(key, walk):
    r, kind = key
    cycle = kind == "C"
    physical(r, cycle, walk)
    require(len(walk) == LENGTHS[key], "wrong length")
    board = set(product(range(3*r+1), repeat=2))
    central = set(product(range(r, 2*r+1), repeat=2))
    corners = {p for p in board if all(x < r or x > 2*r for x in p)}
    counted = board if r % 2 else {p for p in board if sum(p) % 2}
    if not cycle:
        require({walk[0], walk[-1]} <= corners & counted, "bad path endpoint")
    inside = walk if cycle else walk[1:-1]
    required = counted - corners
    require(required <= set(inside), "omitted compulsory noncorner")

    def fold(x):
        i = x-r
        return i if i % 2 == 0 else r-i

    if r % 2:
        level = {p: sum(map(fold, p)) for p in central}
        high = {p for p in central if level[p] > r-1}
        half_line = {p for p in central if level[p] == r-1 and (p[0]-r) % 2 == 0}
        budget = Counter({p: 2 for p in high})
        budget.update(half_line)
    else:
        dark = {p for p in central if all((x-r) % 2 for x in p)}
        budget = Counter({p: 2 for p in dark})

    charges = Counter()
    seen = set()
    for j in range(len(walk)) if cycle else range(1, len(walk)-1):
        if walk[j] not in corners:
            continue
        pair = frozenset((walk[j-1], walk[(j+1) % len(walk)]))
        u, v = pair
        require(pair <= central and all(abs(x-y) == 1 for x, y in zip(u, v)),
                "corner without a central diagonal")
        require(pair not in seen, "reused diagonal")
        seen.add(pair)
        if walk[j] not in counted:
            continue
        if r % 2:
            payers = pair & high
            if not payers:
                require(level[u] == level[v] == r-1, "missed folded line")
                payers = pair & half_line
        else:
            payers = pair & dark
        # At equality each charged diagonal uses exactly one available site.
        require(len(payers) == 1, "wrong number of charging sites")
        charges.update(payers)
    require(charges == budget, "unsaturated corner bound")
    total = len(required) + sum(charges.values())
    require(len(counted.intersection(inside)) == total, "wrong charged count")
    bound = total if r % 2 else 2*total
    if not cycle:
        bound += 2 if r % 2 else 3
    require(bound == len(walk), "bound mismatch")
    return len(required), sum(charges.values())


def switches(key, walk):
    """Find the alternative corner at each used diagonal from the actual jumps."""
    r, kind = key
    cycle = kind == "C"
    corners = [p for p in product(range(3*r+1), repeat=2)
               if all(x < r or x > 2*r for x in p)]
    ends = set() if cycle else {walk[0], walk[-1]}
    fixed, choices, used = [], {}, set()
    for i in range(len(walk)) if cycle else range(1, len(walk)-1):
        if walk[i] not in corners:
            continue
        a, b = walk[i-1], walk[(i+1) % len(walk)]
        def link(c, p):
            return {abs(c[0]-p[0]), abs(c[1]-p[1])} == {r, r+1}
        pair = {c for c in corners if link(c, a) and link(c, b)}
        require(walk[i] in pair and len(pair) == 2, "corner pair")
        require(used.isdisjoint(pair), "corner pairs overlap")
        used.update(pair)
        other, = pair - {walk[i]}
        changed = walk[:i] + [other] + walk[i+1:]
        if other in ends:
            fixed.append((walk[i], other))
            try:
                physical(r, cycle, changed)
            except ValueError as exc:
                require(str(exc) == "repeated square", "wrong switch rejection")
            else:
                raise ValueError("accepted a repeated endpoint")
        else:
            physical(r, cycle, changed)
            choices[i] = other
    count = r*r if r % 2 == 0 else r*(r+1) - len(ends)
    require(len(choices) == count, "free choices mismatch")
    if key == (3, "P"):
        require(set(fixed) == {((0, 2), (7, 9)), ((2, 9), (9, 2))}, "wrong fixed tips")
    else:
        require(not fixed, "unexpected fixed tip")
    all_changed = [choices.get(i, p) for i, p in enumerate(walk)]
    physical(r, cycle, all_changed)
    require(len(set(walk) - set(all_changed)) == count, "lost a changed square")
    if key == (4, "P"):
        # Both even endpoint choices in the paper work with the same switches.
        tips = {(0, 3): (9, 12), (3, 0): (12, 9)}
        require(ends == set(tips), "wrong even tips")
        for w in (walk, all_changed):
            physical(r, False, [tips[w[0]]] + w[1:-1] + [tips[w[-1]]])
    return count


def split_controls(cycle):
    # Change two joins, preserving every square and all degrees. Check the
    # separated pieces directly as cycles in the original leaper graph.
    for first, second, ends in (
        (8, 20, ((3, 8), (0, 4), (4, 1), (7, 5))),
        (38, 70, ((8, 5), (5, 1), (1, 4), (4, 8))),
    ):
        require(tuple(cycle[i-1] for i in (first, first+1, second, second+1)) == ends,
                "wrong visit labels for the illustrated joins")
        p, q = cycle[first:second], cycle[second:] + cycle[:first]
        require(set(p).isdisjoint(q) and set(p + q) == set(cycle), "bad split")
        for part in (p, q):
            physical(3, True, part)
            physical(3, True, part[::-1])
        print("switch after visits", first, second, "gives two cycles", len(p), len(q))


def controls(cycle):
    def reject(walk, reason):
        for w in (walk, walk[::-1]):
            try:
                physical(4, True, w)
            except ValueError as exc:
                require(str(exc) == reason, f"unexpected rejection {exc}")
            else:
                raise ValueError(f"accepted {reason}")

    reject(cycle[:-1], "illegal closure")
    reject(cycle + cycle[:2], "repeated square")
    # A fresh side square gives a legal first jump but fails on the second.
    a, b, side = (3, 8), (8, 4), (8, 12)
    require(side not in cycle, "control requires the omitted side square")
    i = cycle.index(a)
    w = cycle[i:] + cycle[:i]
    if w[1] != b:
        w = [a] + w[:0:-1]
    require(w[1] == b, "control requires the specified cycle edge")
    physical(4, True, w)
    physical(4, False, [a, side])
    reject([a, side] + w[1:], "illegal jump")


def main(path):
    walks = {}
    for line in path.read_text(encoding="ascii").splitlines():
        key, walk = read_walk(line)
        require(key not in walks, "duplicate example")
        walks[key] = walk
        noncorners, corners = check(key, walk)
        require(check(key, walk[::-1]) == (noncorners, corners), "reversal mismatch")
        free = switches(key, walk)
        require(switches(key, walk[::-1]) == free, "switch reversal mismatch")
        print(*key, "free corner switches", free)
        print(*key, len(walk), "visits, charged noncorners and corners", noncorners, corners)
    require(walks.keys() == LENGTHS.keys(), "missing example")
    split_controls(walks[3, "C"])
    controls(walks[4, "C"])
    print("PASS in both directions, including closure, repetition and insertion controls")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 squarecheck.py [squares.txt]")
    try:
        main(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("squares.txt"))
    except (OSError, ValueError) as error:
        sys.exit(f"FAIL: {error}")
