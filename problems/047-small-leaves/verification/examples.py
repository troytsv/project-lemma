"""Literal labeled checks for the examples in Paper 047. Standard library only."""
from collections import Counter
from itertools import combinations


def check(value, msg):
    if not value:
        raise ValueError(msg)


def shadow(blocks, t):
    return Counter(face for b in blocks for face in combinations(sorted(b), t))


def contained(blocks, t):
    return all(len(b) == len(set(b)) == t + 1 for b in blocks)


def orders(rows, labels, t):
    result = set()
    for i in range(t):
        loads = Counter()
        for row, m in rows.items():
            for subset in combinations(row, i):
                loads[subset] += m
        if any(loads[s] % (t + 1 - i) for s in combinations(labels, i)):
            result.add(i)
    return result


def available(rows, labels, t):
    return {b for b in combinations(labels, t + 1)
            if all(rows[x] > 0 for x in combinations(b, t))}


def triples():
    labels = "abcdefg"
    full = shadow([labels], 2)
    five = ["adg", "beg", "cfg", "ace", "bdf"]
    six = ["adg", "beg", "cfg", "abc", "aef", "dbf"]
    relabel = dict(zip(labels, "1642753", strict=True))
    translated = ["".join(sorted(relabel[x] for x in b)) for b in five]
    check(translated == ["123", "367", "345", "147", "256"], "published example")
    check(all(contained(p, 2) and shadow(p, 2) <= full for p in (five, six)), "old blocks")
    leave = full - shadow(five, 2)
    check(leave == Counter(map(tuple, ("ab", "bc", "cd", "de", "ef", "af"))), "six-cycle")
    check(not orders(leave, labels, 2) and not available(leave, labels, 2), "five stuck")
    check(available(full - shadow(six, 2), labels, 2) == {tuple("cde")}, "six extend")
    check(shadow(six + ["dec"], 2) == full, "restored design")
    check(shadow(five + ["gda"], 2)["a", "g"] == 2, "reversal")
    print("Seven labels: five stuck, six extend, reversing adg repeats ag")


def quadruples():
    v = range(8)
    full = shadow([v], 3)
    system = {b for b in combinations(v, 4) if b[0] ^ b[1] ^ b[2] ^ b[3] == 0}
    check(len(system) == 14 and shadow(system, 3) == full, "quadruple design")
    missing = {(0, 1, 2, 3), (0, 1, 4, 5)}
    ready = full - shadow(system - missing, 3)
    check(available(ready, v, 3) == missing, "two deletions")
    count = 0
    for center in set(combinations(v, 4)) - system:
        owners = {b for b in system if len(set(b) & set(center)) == 3}
        current = (system - owners) | {center}
        loading = shadow(current, 3)
        check(len(owners) == 4 and len(current) == 11 and loading <= full, "exchange")
        rows = full - loading
        check(sum(rows.values()) == 12 and not orders(rows, v, 3), "loads and residues")
        check(all(len(set(r) - set(center)) == 1 for r in rows), "outside labels")
        check(not available(rows, v, 3), "maximality")
        if center == (0, 1, 2, 4):
            check(owners == missing | {(0, 2, 4, 6), (1, 2, 4, 7)}, "displayed owners")
        count += 1
    check(count == 56, "all exchanges")
    print("Eight labels: 14 quadruples, 56 exchanges, each stuck at 11 blocks")


def changes():
    bad = shadow(["012", "034", "135", "245"], 2)
    rows = shadow(["012345"], 2) - bad
    check(rows == Counter(map(tuple, ("05", "14", "23"))), "isolated edges")
    check(orders(rows, "012345", 2) == {1}, "vertex condition")
    octahedron = Counter((i, j, k) for i in (0, 1) for j in (2, 3) for k in (4, 5))
    ring = Counter(tuple(sorted((i, (i+1) % 8, (i+2) % 8))) for i in range(8))
    for test, failure in ((octahedron, 1), (ring, 2)):
        check(orders(test, range(8), 3) == {failure}, "wrong intermediate level")
        check(not available(test, range(8), 3), "spurious tetrahedron")
    for t in range(2, 6):
        v = range(2*t+2)
        x = set(range(t + 1))
        blocks = [(x - {a}) | {a+t+1} for a in x]
        rows = shadow(blocks, t)
        rows.subtract(shadow([x], t))
        check(set(rows.values()) == {0, 1} and sum(rows.values()) == t*(t+1), "simple leave")
        check(not available(rows, v, t) and not orders(rows, v, t), "boundary")
        repeated = [blocks[0], blocks[0]]
        check(set(shadow(repeated, t).values()) == {2}, "weighted input")
    print("The two intermediate levels fail separately. Simple boundary checked for t = 2 through 5.")


if __name__ == "__main__":
    triples()
    quadruples()
    changes()
