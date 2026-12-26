"""Direct controls for the Number Chomp reduction. Requires Python 3.11+."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import isqrt


def require(condition, message):
    if not condition:
        raise SystemExit(f"Control failed: {message}")


def mex(values):
    return next(i for i in range(len(values) + 1) if i not in values)


def mask(indices):
    return sum(1 << i for i in indices)


def gap_examples():
    cases = {
        "0111001": ((4, (5, 7, 10), 3), (5, (4, 7, 8, 11), 0)),
        "0111000": ((4, (5, 6, 7), 1), (5, (4, 6, 7, 8), 2)),
    }
    for word, openings in cases.items():
        def member(z):
            return z >= len(word) or (z >= 0 and word[z] == "0")

        small = [z for z in range(len(word)) if member(z)]
        require(member(0) and all(member(x + y) for x in small for y in small), word)

        @cache
        def value(live):
            return mex({
                value(tuple(y for y in live if not member(y - x))) for x in live
            })

        for x, wanted_board, wanted_value in openings:
            require(member(x) and x > 0, f"{word}, opening {x} legal")
            board = tuple(
                y for y in range(1, x + len(word)) if member(y) and not member(y - x)
            )
            require(board == wanted_board and value(board) == wanted_value,
                    f"{word}, opening {x} remainder and value")
    print("Values after 4 and 5 are 3,0 on 0111001 and 1,2 on 0111000.")


def coin_board(n, edges):
    # Two consecutive five-coin groups per edge, in endpoint order.
    count = n + 10 * len(edges)
    adjacency = [set() for _ in range(count)]
    lit = set(range(n))
    challenges = ([], [])

    def link(i, j):
        require(i != j and j not in adjacency[i], "distinct coin links")
        adjacency[i].add(j)
        adjacency[j].add(i)

    for e, (a, b) in enumerate(edges):
        require(a != b and 0 <= a < n and 0 <= b < n, "edge endpoints")
        for colour in (0, 1):
            first = n + 10 * e + 5 * colour
            if colour == 0:
                lit.add(first)
            for other in [*range(n), *challenges[colour]]:
                link(first, other)
            challenges[colour].append(first)
            for i, j in combinations(range(first, first + 5), 2):
                link(i, j)
            link(first + 1, a)
            link(first + 3, b)
    return tuple(map(frozenset, adjacency)), frozenset(lit)


def participant_slots(adjacency, lit):
    switch = len(adjacency)
    side = switch + 1
    slots = [frozenset() for _ in range(side * side + switch % 2)]
    for i, neighbors in enumerate(adjacency):
        for j in neighbors:
            if i < j:
                slots[i * side + j] = frozenset((i, j))
    for i in lit:
        slots[i * side + switch] = frozenset((i, switch))
    for i in range(side):
        if sum(i in slot for slot in slots) % 2 != (i != switch):
            slots[i * side + i] = frozenset((i,))
    rows = tuple(mask(j for j, slot in enumerate(slots) if i in slot)
                 for i in range(side))
    require(len(slots) % 2 == 1 and all(len(slot) <= 2 for slot in slots), "slot size")
    require(all(row.bit_count() % 2 == (i != switch) for i, row in enumerate(rows)),
            "initial slot degrees")
    for i, j in combinations(range(side), 2):
        linked = i in lit if j == switch else j in adjacency[i]
        require((rows[i] & rows[j]).bit_count() == linked, "shared slot incidence")
    return slots, rows


def legal_slots(rows, unspent, surviving):
    return [i for i in unspent if (surviving & ~rows[i]).bit_count() % 2 == 1]


def graph_examples():
    for n, edges, graph_wins in (
        (0, (), False), (1, (), True), (2, (), False),
        (2, ((0, 1),), True), (2, ((1, 0),), True),
    ):
        neighbors = [frozenset(b if i == a else a for a, b in edges if i in (a, b))
                     for i in range(n)]
        adjacency, lit = coin_board(n, edges)
        slots, rows = participant_slots(adjacency, lit)
        switch = len(adjacency)
        coins = frozenset(range(switch))
        whole = (1 << len(slots)) - 1

        @cache
        def kayles(live):
            return any(not kayles(live - {i} - neighbors[i]) for i in live)

        @cache
        def take_turn(unspent, lights):
            return any(not take_turn(unspent - {i},
                                    (lights ^ adjacency[i]) & (unspent - {i}))
                       for i in lights)

        @cache
        def slot_game(unspent, surviving):
            return any(not slot_game(unspent - {i}, surviving & ~rows[i])
                       for i in legal_slots(rows, unspent, surviving))

        require(kayles(frozenset(range(n))) == take_turn(coins, lit) == graph_wins,
                f"Node Kayles and Take Turn winners on {(n, edges)}")
        require(legal_slots(rows, coins | {switch}, whole) == [switch], "forced switch")
        require(set(legal_slots(rows, coins, whole & ~rows[switch])) == lit,
                "initial lights after the forced move")
        require(slot_game(coins | {switch}, whole) != graph_wins,
                f"slot game after forced switch on {(n, edges)}")
        if n == 1:
            require(slots == list(map(frozenset, ((), (0, 1), (), (1,), ()))),
                    "printed five slots for the one-vertex graph")
            missing_diagonal = (rows[0], rows[switch] & ~(1 << 3))
            require(legal_slots(missing_diagonal, coins | {switch}, whole) == [],
                    "deleting the switch diagonal disables the forced first move")
            require(legal_slots(rows, coins, whole & ~rows[switch]) == [0]
                    and (whole & ~rows[switch] & rows[0]) == 0,
                    "zero-degree participant can still move")

    # Repeated input edge with the opposite orientation exercises distinct coin groups.
    adjacency, lit = coin_board(2, ((0, 1), (1, 0)))
    _, rows = participant_slots(adjacency, lit)
    require(len(rows) == 23, "repeated-edge participant allocation")
    print("Checked five graph winners, repeated-edge incidence and loss of the F diagonal.")


def prime_names(size):
    prime = max(size, 24) + 1
    while any(prime % divisor == 0 for divisor in range(2, isqrt(prime) + 1)):
        prime += 1
    require(size < prime < 2 * size and prime > 24, "prime for the moment coordinates")
    base = 32 * prime
    names = []
    # The leading digit counts summands. With no carries, the remaining
    # digits are power sums through degree 24 over the prime field.
    for index in range(1, size + 1):
        name = 1
        for power in range(1, 25):
            name = base * name + pow(index, power, prime)
        names.append(name)
    require(0 < names[0] and names[-1] < (4 * size + 4) ** 52
            and all(x < y for x, y in zip(names, names[1:])), "name bounds and order")
    return names


def target_value(rows, count):
    # Store values with all original rows present. Compute mex on the support
    # by xoring away previously isolated rows from every option. After a row
    # move the played row would also be isolated in the child, so remove it.
    odd_rows = [hits for hits, number in rows.items() if number % 2]
    values = [len(odd_rows) % 2]
    for live in range(1, 1 << count):
        isolates = sum(not (hits & live) for hits in odd_rows) % 2
        options = {values[live ^ (1 << j)] ^ isolates
                   for j in range(count) if live & (1 << j)}
        for hits in rows:
            if hits & live:
                options.add(values[live & ~hits] ^ isolates ^ 1)
        values.append(mex(options) ^ isolates)
    return values[-1]


def physical_example(vertices):
    slots, participants = participant_slots(*coin_board(vertices, ()))
    count = len(slots) + 10
    block_count = 3 * count + 16
    size = 100 * (4 * count + vertices + 17)
    names = prime_names(size)
    unit = 65536 * ((4 * size + 4) ** 52 + 1)
    J = 50 * unit
    L, d, m = 24 * J, 54 * J, 80 * J
    used = set()

    def coordinate(level, i, v, b):
        index = 100 * i + 5 * v + b
        require(index not in used and 0 <= index < size, "distinct bounded name index")
        used.add(index)
        return level * unit + 1024 * names[index]

    half = [coordinate(50, i, 0, 0) for i in range(count)]
    top = [2 * x for x in half]
    raw = {}

    def raw_row(label, hits):
        require(label not in raw, "distinct raw labels")
        raw[label] = hits

    C, D, K = mask(range(10, count)), 1 << 9, 1
    A, B = mask(range(1, 4)), mask(range(4, 9))
    types = [C, D, C | D | K | A, C | D | K | B]
    types.extend(C | D | mask(map(int, digits))
                 for digits in ("01", "03", "04", "06", "0678", "0458", "0457", "23", "12"))
    types.extend(central | panel for panel in (A, B) for central in (C, D, K))
    for i, hits in enumerate(participants):
        raw_row(coordinate(51, i, 0, 1), hits << 10)
    if vertices == 0:
        raw_row(coordinate(51, 0, 1, 1), D)
    for i, hits in enumerate(types):
        for copy in (0, 1):
            level = 52 if (i, copy) == (18, 1) else 51
            raw_row(coordinate(level, i, copy, 2), hits)
    holes = {}
    probes = []
    for panel in (0, 1):
        for j, width in enumerate((10, 12, 14, 16, 18)):
            previous = 0
            for i in range(block_count):
                p = coordinate(51, i, 4 * j + 2 * panel, 3)
                q = coordinate(51, i, 4 * j + 2 * panel + 1, 3)
                seed = coordinate(150, i, 2 * j + panel, 4)
                require(previous < p < p + width < q < q + width, "block order")
                previous = q + width
                holes[seed] = p
                for label in (p, p + width, q, q + width):
                    raw_row(label, types[2 + panel])
            probes.append((seed, p, q, width))

    centers = {3, 6, 7, 8} | {10 + i for i, s in enumerate(slots) if len(s) == 1}
    if vertices == 0:
        centers.add(9)
    wanted = raw.copy()
    complements = 0
    for i, target in enumerate(top):
        for label, hits in raw.items():
            if hits & (1 << i):
                require(target - label not in wanted, "distinct complements")
                wanted[target - label] = 1 << i
                complements += 1
        if i in centers:
            require(half[i] not in wanted, "distinct center")
            wanted[half[i]] = 1 << i
    labels = set(wanted)
    sorted_labels = sorted(labels)
    require(all(y - x >= 10 for x, y in zip(sorted_labels, sorted_labels[1:])),
            "label spacing")
    require(45 * unit < min(labels) <= max(labels) < 55 * unit, "label band")
    require(all(label % 2 == 0 for label in labels), "even sparse labels")
    require(all(90 * unit < seed - max(labels) <= seed - min(labels) < 110 * unit
                for seed in holes), "fresh term band")
    require(len(probes) == 10 and len(holes) == 10 * block_count, "panel coverage")

    expected = (
        (11, 490, 2000, 13897, 5, 15902, 174922, 787),
        (15, 610, 2480, 27131, 5, 29616, 444240, 806),
    )[vertices]
    sizes = (count, len(holes), len(raw), complements, len(centers), len(labels),
             len(labels) * count, (m + d).bit_length())
    require(sizes == expected, f"physical counts for {vertices} vertices")
    top_set = set(top)

    def in_W(x):
        if not 90 * unit < x < 110 * unit:
            return False
        return (any(seed - x in labels and seed - x != p for seed, p in holes.items())
                or (x not in top_set and any(x - row in labels for row in labels)))

    def member(x, restored=None):
        offset = x - m
        second = offset - 2 * L
        return (x == 0 or offset == 0 or offset >= d or offset - L in labels
                or second == restored or in_W(second))

    def survives(move, point, restored=None):
        return point > 0 and member(point, restored) and not member(point - move, restored)

    require(member(0) and not member(m - 1) and member(m)
            and not member(m + d - 1) and member(m + d) and m + d < 2 * m,
            "multiplicity and conductor boundaries")
    targets = [2 * m + 2 * L + target for target in top]
    require(all(survives(m, target) for target in targets), "targets survive m")
    actual = {}
    for row in labels:
        point = m + L + row
        require(survives(m, point), "labelled rows survive m")
        hits = mask(j for j, target in enumerate(targets) if member(target - point))
        require(hits == wanted[row], "physical incidence")
        actual[row] = hits
    require({i for i in range(count) if sum((h >> i) & 1 for h in actual.values()) % 2}
            == centers, "parity of column supports")
    isolates = m - 1 - count - len(labels)
    require(isolates > 0 and isolates % 2 == 0, "unlabelled isolated row count")

    for seed, p, q, width in probes:
        target = 2 * m + 3 * L + seed
        first = m + L + p
        require(survives(first, target) and survives(target, first), "missing-term probe")
        require(not survives(first, target, restored=seed - p),
                "restoring the missing term would delete the probe")
        require(all(not survives(m + L + row, target)
                    for row in (p + width, q, q + width, max(labels))),
                "shifted, second and guard rows delete the probe")
    counts = Counter(actual.values())
    value = target_value(counts, count)
    require(value == 1 - vertices, "value after opening m")
    if vertices == 0:
        require(counts[0] == 1, "empty graph has its isolated switch row")
        del counts[0]
        counts[C] += 1
        require(target_value(counts, count) != value, "hitting the constant slot changes value")
    print(f"The physical control with {vertices} vertices has {len(labels):,} labels, "
          f"{len(labels) * count:,} incidences, {len(holes)} four-row blocks, "
          f"10 missing-term probes, value {value} after m, {sizes[-1]} bits in the length.")


if __name__ == "__main__":
    gap_examples()
    graph_examples()
    physical_example(0)
    physical_example(1)
    print("The scope is prime-moment names, sparse membership and the listed openings.")
