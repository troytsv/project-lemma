"""Check the five simultaneous requests in the 25-point cover."""

from collections import Counter
from itertools import combinations
from math import comb


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def subsets(points, size):
    return map(frozenset, combinations(sorted(points), size))


def digits(points):
    return "".join(map(str, sorted(points)))


def main():
    V = frozenset(range(1, 26))
    D = frozenset(range(1, 9))
    U = frozenset(range(1, 6))
    outside = V - D
    # Six-set centers and the one face left unprotected at each.
    rows = [("234567", "34567"), ("134567", "34567"), ("124568", "12568"),
            ("123568", "12568"), ("123478", "23478")]
    centers = {}
    protected = set()
    for center, skip in rows:
        H, F = frozenset(map(int, center)), frozenset(map(int, skip))
        faces = set(subsets(H, 5))
        check(H <= D and len(H) == 6 and F in faces, center)
        centers[H] = F
        protected.update(faces - {F})
    check(len(protected) == 25 and protected.isdisjoint(centers.values()), "faces")

    base = {D | {9}, D | {10}}
    triples = [frozenset(range(i, i + 3)) for i in range(11, 26, 3)]
    special = base | {H | T for H in centers for T in triples}
    check(len(special) == 27 and all(X <= V and len(X) == 9 for X in special), "sizes")

    # Each other block has a trace on D containing no protected face.
    traces = {A for size in range(9) for A in subsets(D, size)}
    free = {A for A in traces if not any(F <= A for F in protected)}
    check(all((X & D) not in free for X in special), "disjoint block families")
    check({digits(A) for A in free if len(A) == 6} == {"345678", "125678"},
          "six-sets inside D avoiding every protected face")

    def degree(S):
        """Number of blocks through S, for S contained in D."""
        check(S <= D, "degree domain")
        return (sum(S <= X for X in special)
                + sum(comb(len(outside), 9 - len(A)) for A in free if S <= A))

    # For each free trace, three fresh outside points complete any six-set.
    covered = {T for X in special for T in subsets(X, 6)}
    needed = {A | R for A in traces - free if len(A) <= 6
              for R in subsets(outside, 6 - len(A))}
    check(needed <= covered, "uncovered protected extension")
    check(len(outside) - 6 >= 3, "outside supply")
    total = len(needed) + sum(comb(len(outside), 6 - len(A)) for A in free if len(A) <= 6)
    blocks = degree(frozenset())
    check(total == comb(25, 6) and len(needed) == 451 and blocks == 1964717, "totals")

    # A subset of D of degree two has exactly the two base blocks.
    check(degree(D) == 2 and degree(U) == 2382, "base and receiver")
    pool = sorted(p for p in D - U if degree(U | {p}) == 2)
    check(pool == [6, 7, 8], "three equal incidences")
    requests = []
    for H in subsets(D, 6):
        if degree(H) != 7:
            continue
        hits = Counter(p for X in special if H <= X for p in X - H)
        check(hits == Counter(V - H) + Counter(D - H), "paired exterior labels")
        hot = {p for p in H if degree(H - {p}) == 7}
        # Deleting the sole nonhot point leaves exactly the skipped face.
        check(len(hot) == 5 and hot == centers[H], "hot faces")
        for P in subsets(hot, 2):
            i, c = sorted(D - H)
            if U not in ((H - P) | {i}, (H - P) | {c}):
                continue
            K = D - P
            check(degree(K) == 2, "opposite center")
            for z in (i, c):
                Y = (H - P) | {z}
                check(degree(Y) > 8, "ordinary receiver without discount")
                check(all(degree(Y | {p}) == 2 for p in P), "same two blocks")
            check((H - P) | {i} == U, "smaller choice")
            requests.append((i, c, digits(P), digits(K - {i})))
    requests.sort()
    check(requests == [(1, 8, "67", "23458"), (2, 8, "67", "13458"),
                       (3, 7, "68", "12457"), (4, 7, "68", "12357"),
                       (5, 6, "78", "12346")], "simultaneous requests")

    unit = 234600
    refined = 195500
    full = len(requests) * unit
    check(full - len(pool) * unit == 469200, "smaller choice against general cap")
    check(full - len(pool) * refined == 586500, "smaller choice against refined cap")
    uses = Counter(int(p) for _, _, pair, _ in requests for p in pair)
    loads = [uses[p] * (unit // 4) for p in pool]
    check(loads == [234600, 175950, 175950] and sum(loads) * 2 == full, "pair split")
    check(max(loads) - refined == 39100, "pair split against refined cap")
    share, remainder = divmod(sum(loads), len(pool))
    check(remainder == 0 and share == refined, "class split")

    print(f"{blocks} blocks cover {total} six-sets. {len(needed)} require special blocks.")
    print("Hot pairs for omitted labels 1 to 5 =", *(row[2] for row in requests))
    print("Smaller label only, excess over general and refined totals =",
          full - len(pool) * unit, full - len(pool) * refined)
    print("Half to each face, then by pair =", *loads)
    print("Largest excess over the refined allowance =", max(loads) - refined)
    print("Half to each face, then by class =", *([share] * len(pool)))


if __name__ == "__main__":
    main()
