"""Check the labelled packings in Completing Steiner packings one link at a time."""

from itertools import combinations
from math import comb


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def digits(text):
    """Compact notation for sets on labels 0 through 7 only."""
    return [tuple(map(int, word)) for word in text.split()]


def display(rows):
    return " ".join("".join(map(str, row)) for row in rows)


def leave(v, t, blocks):
    """Cross off actual rows. A duplicate block also repeats a row."""
    free = set(combinations(range(v), t))
    for block in blocks:
        check(len(block) == 4 and tuple(sorted(set(block))) == block
              and all(x in range(v) for x in block), f"invalid block {block}")
        for row in combinations(block, t):
            check(row in free, f"row {row} reused by {block}")
            free.remove(row)
    return free


def inspect(v, t, old, expected, additions):
    missing = leave(v, t, old)
    check(missing == set(expected), f"unexpected leave {sorted(missing)}")
    available = {block for block in combinations(range(v), 4)
                 if all(row in missing for row in combinations(block, t))}
    check(available == set(additions), f"unexpected additions {sorted(available)}")
    if additions:
        check(not leave(v, t, old + additions), "rows still missing after repair")
    else:
        check(missing, "expected a nonempty leave with no legal addition")
    return missing


def graph_zero(old, missing, edges, eligible):
    graph = {(a, b) for x, a, b in missing if x == 0}
    check(sum(0 in block for block in old) == 5, "wrong old degree at 0")
    check(len(graph) == comb(7, 2) - 5 * comb(3, 2) == 6, "wrong link size")
    check(graph == set(digits(edges)), "wrong edges at 0")
    closed = {}
    for x in range(1, 8):
        neighbors = {y for edge in graph if x in edge for y in edge if y != x}
        closed[x] = tuple(sorted({x} | neighbors))
    trials = {x: set(combinations(group, 2)) <= graph
              for x, group in closed.items() if len(group) == 3}
    check(set(trials) == eligible, "wrong test points")
    check(len(set(trials.values())) == 1, "no choice or conflicting answers")
    answer = all(trials.values())
    print("Old blocks     ", display(old))
    print("Missing triples", display(sorted(missing)))
    print("Graph 0        ", display(sorted(graph)), "   Completion", "yes" if answer else "no")
    return closed, answer


def eight_labels():
    common = digits("0167 0257 0347 0356 1256 1346 1357 2345 2367 4567")
    good = common + digits("0246")
    bad = common + digits("0124")
    extras = digits("0123 0145 1247")
    yes = inspect(8, 3, good, digits("012 013 014 015 023 045 123 124 127 145 147 247"),
                  extras)
    no = inspect(8, 3, bad, digits("013 015 023 026 045 046 123 127 145 147 246 247"), [])
    a, first = graph_zero(good, yes, "12 13 14 15 23 45", {2, 3, 4, 5})
    b, second = graph_zero(bad, no, "13 15 23 26 45 46", {1, 2, 3, 4, 5, 6})

    check(first and not second, "link decisions disagree with the block check")
    check(a[2] == (1, 2, 3) and a[4] == (1, 4, 5), "wrong triangles")
    check(sum(1 in row for row in yes) == 9, "label 1 cannot replace anchor 0")
    check(b[1] == (1, 3, 5) and (0, 3, 5) not in no, "missing obstruction")
    check([block for block in bad if {0, 3, 5}.issubset(block)] == [(0, 3, 5, 6)],
          "wrong owner of 035")
    check(b[7] == (7,) and not list(combinations(b[7], 2)), "wrong isolate")
    print("Legal additions with 0246", display(extras))
    print("With 0124, 035 is used by 0356. Vertex 7 has degree zero.")

    near = good + digits("0123")
    inspect(8, 3, near, digits("014 015 045 124 127 145 147 247"), digits("0145 1247"))
    print("After adding 0123, only 0145 and 1247 remain.")


def pairs():
    # Rounding 21/6 down would count two blocks missing after one old block.
    left = leave(7, 2, [(0, 1, 2, 3)])
    check(len(left) == 15 and divmod(len(left), 6) == (2, 3), "lost the remainder")

    base = (0, 1, 3, 9)
    old = [tuple(sorted((x + i) % 13 for x in base)) for i in range(1, 13)]
    inspect(13, 2, old, combinations(base, 2), [base])
    print("On seven labels 0123 leaves 15 pairs. On thirteen only {0, 1, 3, 9} fits.")


if __name__ == "__main__":
    eight_labels()
    pairs()
