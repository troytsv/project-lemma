"""Reconstruct both optima on small graphs and check actual indexed matrices."""
from collections import Counter
from itertools import combinations, product


def require(ok, message):
    if not ok:
        raise ValueError(message)


def graph(a, b):
    return list(product(range(a), range(a, a + b)))


def sizes(n, edges, removed):
    """All possible numbers of ones, including independent component flips."""
    live = set(range(n)) - removed
    adj = {x: [] for x in live}
    for i, j in edges:
        if i in live and j in live:
            adj[i].append(j)
            adj[j].append(i)
    possible = {0}
    while live:
        start = live.pop()
        color = {start: 0}
        queue = [start]
        for i in queue:
            for j in adj[i]:
                if j in color:
                    if color[i] == color[j]:
                        return set()
                else:
                    color[j] = 1 - color[i]
                    live.remove(j)
                    queue.append(j)
        one = sum(color.values())
        possible = {x + c for x in possible for c in (one, len(color) - one)}
    return possible


def costs(n, edges):
    ordinary = None
    for d in range(n + 1):
        for lost in combinations(range(n), d):
            counts = sizes(n, edges, set(lost))
            if counts and ordinary is None:
                ordinary = d
            if any(abs(n - d - 2 * one) <= 1 for one in counts):
                return ordinary, d
    raise ValueError("even the empty graph was rejected")


def check_rows(edges, rows):
    # Columns are edges followed by U. Sets of required observations are
    # defined by the actual endpoint intersections. The all-zero edge vector,
    # each singleton and each allowed pair, with either U, witness feasibility.
    m = len(edges)
    universe = {(0, 0), (0, 1), (1, 0), (1, 1)}
    free = set(range(m + 1))
    for i, j in combinations(range(m + 1), 2):
        expected = universe
        if j != m and set(edges[i]).isdisjoint(edges[j]):
            expected = universe - {(1, 1)}
            free.difference_update((i, j))
        if {(r[i], r[j]) for r in rows} != expected:
            return False
    return free == {m}


def attain(n):
    a = 2 if n == 6 else (n - 1) // 3
    b = n - a
    edges = graph(a, b)
    original = [(i, int(i < a)) for i in range(n)]
    if b - a - 1 < a:
        # Shorten the larger side until the classes differ by one.
        copy = set(range(2 * a + 1, n))
        ones = set(range(a))
    else:
        # Remove the entire smaller side. The remaining vertices are isolated.
        copy = set(range(a))
        ones = set(range(a, a + b // 2))
    labels = [(v, int(v in ones)) for v in range(n)] + [(v, 1) for v in sorted(copy)]
    labels.sort(key=lambda pair: -pair[1])

    def star(pair):
        v, bit = pair
        return tuple(int(v in edge) for edge in edges) + (bit,)

    old, new = list(map(star, original)), list(map(star, labels))
    require(len(new) == n + (n - 1) // 3, "size")
    require(check_rows(edges, old) and check_rows(edges, new), "graph coverage")
    require(new[0][-1] == 1 and sum(r[-1] for r in new) == len(new) // 2, "standard")
    require(Counter(r[:-1] for r in new) == Counter(r[:-1] for r in old)
            + Counter(old[v][:-1] for v in copy), "multiplicity")
    require(not check_rows(edges, new[:-1] + new[:1]), "lost vertex or bit")
    return a, b


def extra_column():
    # Pairwise observations can conceal a three-column dependency. Keep the
    # last three entries of all six tests, repeat one index, and orient the
    # first column with three ones. Try every choice before permuting rows.
    tests = [tuple(map(int, bits)) for bits in
             ("0000", "0111", "1010", "1011", "1100", "1101")]

    def all_four(rows):
        return all(len({(r[i], r[j]) for r in rows}) == 4
                   for i, j in combinations(range(4), 2))

    def parity(rows):
        return all(r[0] == r[1] ^ r[2] for r in rows)

    require(all_four(tests) and parity(tests), "hidden interaction")
    unrestricted = restricted = 0
    for i in range(6):
        for support in combinations(range(7), 3):
            rebuilt = [(int(j in support), *r[1:])
                       for j, r in enumerate(tests + [tests[i]])]
            if all_four(rebuilt):
                unrestricted += 1
                restricted += int(parity(rebuilt))
    require((unrestricted, restricted) == (132, 0), "free vs forced")
    print("210 indexed replacements, 132 free successes, none under the hidden parity rule")


def main():
    tested = 0
    for n in range(5, 12):
        for a in range(2, n // 2 + 1):
            b = n - a
            require(costs(n, graph(a, b)) == (0, min(a, max(0, b - a - 1))),
                    "bipartite deletion formula")
            tested += 1
    cycles = [(i, (i + 1) % 5) for i in range(5)]
    require(costs(5, cycles) == (1, 1), "odd cycle")
    require(costs(10, graph(2, 3) + [(i + 5, j + 5) for i, j in graph(2, 3)])
            == (0, 0), "independent component flips")
    require(costs(6, graph(3, 3)) == (0, 0), "wrong six-vertex split")
    # Two disjoint edges of K(2,2) meet all vertices. No star shows 00.
    square = graph(2, 2)
    require((0, 0) not in {(int(v in square[0]), int(v in square[3])) for v in range(4)},
            "the five-vertex premise")
    require(not set.intersection({0, 1}, {1, 2}, {0, 2}), "triangle without a center")
    print(f"{tested} bipartite minima, odd cycle and independent flips, endpoint controls")
    splits = [attain(n) for n in range(6, 20)]
    require(splits[:4] == [(2, 4), (2, 5), (2, 6), (2, 7)], "threshold labels")
    print("14 sharp indexed examples, both balance branches, repeated projections and deletions")
    extra_column()


if __name__ == "__main__":
    main()
