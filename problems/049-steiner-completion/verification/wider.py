"""Two packings of 334 four-sets on 64 labels, checked on all 2,016 pairs."""

from collections import Counter
from itertools import combinations, product

# Slots h, 0, 1, w start at 0, 16, 32, 48. Vector (u,v) has offset 4*u+v.
# Field elements are 0, 1, w, w+1. Addition is xor and w*w = w+1.
F = range(4)
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
PAIRS = set(combinations(range(64), 2))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def lines():
    for base in (0, 16, 32, 48):
        for u in F:
            yield tuple(base + 4*u + v for v in F)
        for slope, shift in product(F, repeat=2):
            yield tuple(base + 4*u + (MUL[slope][u] ^ shift) for u in F)


def word(x, y, twist):
    wx = 4*MUL[2][x // 4] + MUL[2][x % 4]
    # Swap 0 and c in slot 0 only in the subarray x,y in {(0,v)}.
    z = 1 - y if twist and x < 4 and y in (0, 1) else y
    return x, 16 + z, 32 + (y ^ x), 48 + (y ^ wx)


def counts(blocks):
    for b in blocks:
        require(len(b) == 4 and tuple(sorted(set(b))) == b and 0 <= b[0] and b[-1] < 64,
                f"invalid block {b}")
    return Counter(p for b in blocks for p in combinations(b, 2))


def verify(blocks, expected):
    loads = counts(blocks)
    repeated = sorted(p for p in loads if loads[p] > 1)
    require(not repeated, f"repeated pairs {repeated}")
    holes = PAIRS - set(loads)
    require(holes == expected, f"wrong missing pairs {sorted(holes ^ expected)}")
    require(len(blocks) == (334 if holes else 336), "wrong block count")
    return holes


def packing(twist):
    table = {(x, y): word(x, y, twist) for x, y in product(range(16), repeat=2)}
    host = set(lines()) | set(table.values())
    verify(host, set())
    deleted = {table[0, 0], table[4, 0]}
    require(deleted == {(0, 17 if twist else 16, 32, 48), (4, 16, 36, 56)}, "deletions")
    before = host - deleted
    holes = verify(before, set(counts(deleted)))
    if twist:
        print("Host", len(host), "blocks. After deletion", len(before), "blocks.")
        print("Before exchange, neighbors of 0", sorted(v for u, v in holes if u == 0))
    # Select by the original y, even when its slot 0 symbol has changed.
    out = {table[x, y] for x in (0, 4) for y in (1, 5, 9, 13)}
    incoming = {(h ^ 4, i, j, w) for h, i, j, w in out}
    old = (before - out) | incoming
    require(len(host - old) == 10 and len(old - host) == 8, "wrong exchange")
    if twist:
        holes = (holes - {(0, 17), (4, 16)}) | {(0, 16), (4, 17)}
    graph = verify(old, holes)
    print("Twisted" if twist else "Untwisted", "exchange,", len(old), "blocks, neighbors of 0",
          sorted(v for u, v in graph if u == 0))
    return old, graph, deleted


def main():
    old, graph, _ = packing(True)
    # Every new block must meet all four slots. Only 0 or 4 can represent h.
    require(all(i // 16 != j // 16 for i, j in graph), "free pair within a slot")
    require({i for i, j in graph if i < 16} == {0, 4}, "wrong h labels")
    for h, triple, owner in [(0, (16, 32, 48), (1, 16, 32, 51)),
                             (4, (17, 36, 56), (5, 17, 36, 59))]:
        require(tuple(sorted(j for i, j in graph if i == h)) == triple, "neighbors")
        clash = triple[:2]
        require([b for b in old if set(clash).issubset(b)] == [owner], "wrong owner")
        print("Blocked at", h, "by", clash, "in", owner)

    plain, _, deleted = packing(False)
    verify(plain | deleted, set())
    print("Without the twist, restoring both blocks gives 336 blocks.")

    # Undo only the change indexed by x = 0, y = c. Check duplicates first.
    wrong = (old - {(4, 16, 33, 49)}) | {(0, 16, 33, 49)}
    repeats = {p: n for p, n in counts(wrong).items() if n > 1}
    require(len(wrong) == 334 and repeats == {(0, 33): 2, (0, 49): 2}, "wrong control")
    print("One missed switch, first repeated pair", min(repeats))


if __name__ == "__main__":
    main()
