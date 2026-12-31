"""Reconstruct the fourth- and fifth-power partitions and check every cell.

Usage: python3 -I -B verification/physical.py
Only the standard library is needed. No Lean objects, generated witnesses or files.
"""

from collections import defaultdict
from itertools import combinations, product
from math import prod

# Watson, p. 9, printed orientation. The last row denotes a wildcard.
M = ("111000", "100110", "010101", "001011", "111111")
EDGES = tuple(combinations("0123", 2))
ROWS = tuple(map("".join, product("0123*", repeat=4)))
COLS = tuple(product(range(6), repeat=4))
WORDS = frozenset(x for x in ROWS if "*" not in x)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def reject(test, why):
    try:
        test()
    except ValueError as exc:
        check(str(exc) == why, f"wrong rejection: {exc}")
        return
    raise ValueError(f"did not reject {why}")


def matrix(rows):
    incidence = tuple("".join("1" if v == "*" or v in e else "0" for e in EDGES)
                      for v in "0123*")
    check(rows == incidence, "base incidence")


def star(w):
    return tuple(w[:i] + "*" + w[i+1:] for i in range(4))


def truth():
    # Use the printed digits exclusively on this side of the comparison.
    codes = {"0123*"[i]: tuple(map(int, row)) for i, row in enumerate(M)}
    return {x: bytes(prod(codes[a][j] for a, j in zip(x, c)) for c in COLS) for x in ROWS}


def omissions(odd):
    if odd:
        return frozenset("".join(w) for w in product("03", repeat=4) if w.count("3") % 2 == 0)
    return frozenset(a+a+b+b for a in "0123" for b in "0123")


def selected(edges, odd):
    # Recover each bit from the actual corner, with no bit vector as an input.
    def cross(f, g):
        return f[0] == g[1] or f[1] == g[0]

    target = 1 if odd else 1 ^ cross(*edges[:2]) ^ cross(*edges[2:])
    return tuple("".join(w) for w in product(*edges)
                 if sum(a == e[1] for a, e in zip(w, edges)) % 2 == target)


def check_words(active, odd):
    check(active == WORDS - omissions(odd), "omission set")


def rectangles(odd):
    # Build explicit lists of columns, including one for each retained row.
    direct = {}
    for x in ROWS:
        if x.count("*") != 1:
            axes = [[j for j, edge in enumerate(EDGES) if a == "*" or a in edge] for a in x]
            direct[x] = tuple(product(*axes))
    check(len(direct) == 369 and all(direct.values()), "retained rows")
    active = defaultdict(list)
    for c in COLS:
        edges = tuple(EDGES[j] for j in c)
        corners = selected(edges, odd)
        check(len(set(corners)) == len(corners) == 8, "corners")
        # 32 lines per box, each with one active endpoint.
        erased = [x for w in corners for x in star(w)]
        check(len(set(erased)) == 32, "repeated line")
        for w in corners:
            active[w].append(c)
    check_words(active.keys(), odd)
    check(len(active) == (248 if odd else 240), "active word count")
    return [((x,), cs) for x, cs in direct.items()] + [
        (star(w), cs) for w, cs in sorted(active.items())
    ]


def compare(hits, target):
    for x in ROWS:
        if hits[x] != target[x]:
            j = next(j for j in range(len(COLS)) if hits[x][j] != target[x][j])
            raise ValueError(f"cell {x}, {COLS[j]}: {hits[x][j]} hits instead of {target[x][j]}")


def expand(family):
    # Integer addition, so even a second hit on a one must fail.
    pos = {c: j for j, c in enumerate(COLS)}
    hits = {x: bytearray(len(COLS)) for x in ROWS}
    for rows, cols in family:
        for x in rows:
            for c in cols:
                hits[x][pos[c]] += 1
    return hits


def table(family):
    expected = ("*100", "0*00", "01*0", "010*")
    check(star("0100") == expected, "table rows")
    for c, words in (
        ((0, 3, 1, 2), ("0100",) * 4),
        ((1, 3, 1, 2), ("2100", "0200", "0120", "0103")),
    ):
        actual = []
        for x in expected:
            (s,) = [rows for rows, cols in family if x in rows and c in cols]
            # Recover the name from the four erased rows, not from the parity formula.
            w = "".join(next(a for a in axis if a != "*") for axis in zip(*s))
            check(star(w) == s, "table star")
            actual.append(w)
        check(tuple(actual) == words, "table assignment")
        print(" ".join("".join(EDGES[i]) for i in c), *actual)


def erased(w):
    return tuple(w[:i] + "*" + w[i+1:] for i in range(len(w)))


def strings(alphabet, k):
    return tuple(map("".join, product(alphabet, repeat=k)))


def printed_row(x):
    # One bit per column in lexicographic order. Prefixing a row symbol
    # concatenates six copies, replacing the rejected copies by zero.
    bits, width = 1, 1
    for a in reversed(x):
        digits = M["0123*".index(a)]
        bits = sum(bits << (width*j) for j, d in enumerate(digits) if d == "1")
        width *= 6
    return bits


def masks(k, odd):
    # Create all column masks independently of printed_row.
    centers = defaultdict(int)
    through = [{a: 0 for a in "0123*"} for _ in range(k)]
    for j, col in enumerate(product(EDGES, repeat=k)):
        bit = 1 << j
        for i, (a, b) in enumerate(col):
            through[i][a] |= bit
            through[i][b] |= bit
            through[i]["*"] |= bit
        for w in selected(col, odd):
            centers[w] |= bit
    return centers, through


def single_mask(x, through):
    m = (1 << 6**len(x)) - 1
    for a, axis in zip(x, through, strict=True):
        m &= axis[a]
    return m


def legal(rows):
    # Ignore column sets here. Infer the center from its erasures.
    if len(rows) == 1 and rows[0].count("*") != 1:
        return True
    stars = [x for x in rows if x.count("*") == 1]
    if not stars:
        return False
    k = len(rows[0])
    if k == 1:
        return len(stars) == 1 and len(rows) <= 2
    letters = [set(axis) - {"*"} for axis in zip(*stars, strict=True)]
    if any(len(s) != 1 for s in letters):
        return False
    w = "".join(next(iter(s)) for s in letters)
    return set(stars) == set(erased(w)) and set(rows) - set(stars) <= {w}


def audit(k, labels, restricted):
    # A separate disjointness test is essential: OR alone checks only a cover.
    target = {x: printed_row(x) for x in strings("0123*", k)}
    seen = dict.fromkeys(target, 0)
    live = 0
    for rows, mask in labels:
        check(0 <= mask and mask.bit_length() <= 6**k, "column range")
        check(len(set(rows)) == len(rows) and set(rows) <= target.keys(), "row set")
        if not rows or not mask:
            continue
        live += 1
        check(not restricted or legal(rows), "row restriction")
        for x in rows:
            check(not seen[x] & mask, "repeated hit")
            check(not mask & ~target[x], "zero hit")
            seen[x] |= mask
    check(seen == target, "missed one")
    check(sum(m.bit_count() for m in seen.values()) == 18**k, "Hamming weight")
    return live


def fixed(k):
    centers, through = masks(k, True)
    extremes = set(strings("03", k))
    attach = {w for w in extremes if w.count("3") % 2 == 1}
    check(len(attach) == len(extremes - attach) == 2**(k-1), "split")
    check(set(centers) == set(strings("0123", k)) - (extremes - attach), "absent words")
    check({w for w, cols in centers.items() if cols == single_mask(w, through)} == attach,
          "permanent ones")
    stars = [(erased(w) + ((w,) if w in attach else ()), cols)
             for w, cols in sorted(centers.items())]
    other = [((x,), single_mask(x, through)) for x in strings("0123*", k)
             if x.count("*") != 1 and x not in attach]
    return stars, other


def layers():
    # Validate the length guard. With one position the wildcard does
    # not force the center to be an endpoint of a given edge.
    cover = [((x, "*"), printed_row(x)) for x in "0123"]
    check(all(sum(bool(m & (1 << j)) for _, m in cover) == 2 for j in range(6)), "cover degree")
    reject(lambda: audit(1, cover, False), "repeated hit")
    base = [((x,), printed_row(x)) for x in "0123*"]
    check(audit(1, base, True) == 5 < 5 + 4 - 2 - 1, "first length")
    check(not printed_row("0") & (1 << 3) and printed_row("*") & (1 << 3), "invisible center")
    for k, price in ((2, 29), (3, 133), (4, 609), (5, 2837)):
        stars, other = fixed(k)
        labels = stars + other
        check(audit(k, labels, True) == len(labels) == price ==
              5**k + 4**k - (k * 4**(k-1) + 2**k), "full-star total")
        print(f"length {k} fixed with attachments: {len(stars)} stars + {len(other)} singles"
              f" = {price}, {30**k} cells")
        if k == 2:
            # Split one center across two labels, allow two ways of being empty.
            rows, mask = stars[0]
            low = mask & -mask
            check(mask != low, "nontrivial split")
            split = [(rows, low), (rows, mask ^ low), (("**", "*0"), 0), ((), 1)]
            check(audit(k, split + labels[1:], True) == price + 1, "empty labels")
            reject(lambda: audit(k, split + labels[1:] + [(rows, low)], True), "repeated hit")
            reject(lambda: audit(k, split[1:] + labels[1:], True), "missed one")
            foreign = erased("03") + ("00",)
            check(all(printed_row(x) & 4 for x in foreign), "foreign attachment all ones")
            reject(lambda: audit(k, [(foreign, 4)], True), "row restriction")
            reject(lambda: audit(k, [(("*0",), 1)], True), "row restriction")
            reject(lambda: audit(k, [(("00",), 1 << 35)], True), "zero hit")
            # Interior 11 has some active columns, not all. Replacing its
            # singleton by just an attachment loses the 01,01 cell.
            altered = [(rs + (("11",) if rs == erased("11") else ()), m)
                       for rs, m in labels if rs != ("11",)]
            check(any(rs[-1] == "11" and not m & 1 for rs, m in altered), "interior letter")
            reject(lambda: audit(k, altered, True), "missed one")

    # At five, replace exactly 256 of the separate rows. A free first
    # coordinate repeats the same suffix mask once per initial edge.
    def special(x):
        return x[0] == "*" and x[1:].count("*") == 1
    keep = [(rs, mask) for rs, mask in other if not special(rs[0])]
    adaptive, _ = masks(4, False)
    suffix = [(tuple("*"+x for x in erased(w)), sum(m << (j*6**4) for j in range(6)))
              for w, m in sorted(adaptive.items())]
    check(set(adaptive) == WORDS - omissions(False), "paired suffixes")
    check({x for rs, _ in suffix for x in rs} == {x for (x,), _ in other if special(x)},
          "suffix row layer")
    check((len(stars), len(other) - len(keep), len(suffix),
           sum("*" not in x for (x,), _ in keep), len(keep)) == (1008, 256, 240, 1008, 1573),
          "fifth layers")
    fifth = suffix + keep + stars
    check(audit(5, fifth, False) == len(fifth) == 2821 < 2837, "fifth total")
    reject(lambda: audit(5, fifth, True), "row restriction")
    print("length 5 grouped: 1008 + 1008 + 240 + 565 = 2821, 24300000 cells")
    print("Split and empty labels passed. Eight layer controls rejected.")


def main():
    matrix(M)
    check((len(ROWS), len(COLS), len(WORDS)) == (625, 1296, 256), "index range")
    target = truth()
    ones = sum(map(sum, target.values()))
    zeros = len(ROWS) * len(COLS) - ones
    check((ones, zeros) == (104976, 705024), "wrong totals")
    check(target["1231"][COLS.index((0, 1, 2, 3))] == 1 and
          target["1231"][COLS.index((3, 2, 1, 0))] == 0, "orientation control")
    for odd in (True, False):
        family = rectangles(odd)
        compare(expand(family), target)
        check(len(family) == (617 if odd else 609), "budget")
        print("fixed odd" if odd else "paired", len(family), "rectangles;",
              ones, "ones hit once;", zeros, "zeros untouched")
    check(all(legal(rs) for rs, _ in family), "paired star format")
    table(family)
    # Each alteration has its own passing neighbor above.
    reject(lambda: matrix(("011000",) + M[1:]), "base incidence")
    for odd, included, excluded in ((True, "0003", "0000"), (False, "0100", "0011")):
        wrong = (WORDS - omissions(odd) - {included}) | {excluded}
        check(len(wrong) == (248 if odd else 240), "negative control changes size")
        reject(lambda: check_words(wrong, odd), "omission set")
    reject(lambda: compare(expand(family[1:]), target),
           "cell 0000, (0, 0, 0, 0): 0 hits instead of 1")
    # The last letter is outside edge 01. Erasing that letter alone hides the error.
    bad = star("0002")
    check([target[x][0] for x in bad] == [0, 0, 0, 1], "one erasure")
    # Insert the duplicate and the forbidden hit separately. Their order must not matter.
    def extra(row):
        compare(expand(family + [((row,), [(0, 0, 0, 0)])]), target)
    reject(lambda: extra(bad[3]), "cell 000*, (0, 0, 0, 0): 2 hits instead of 1")
    reject(lambda: extra(bad[0]), "cell *002, (0, 0, 0, 0): 1 hits instead of 0")
    print("810000 cells per partition. Table and six negative controls passed.")
    layers()


if __name__ == "__main__":
    main()
