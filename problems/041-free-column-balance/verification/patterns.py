"""Check the nine columns directly from the forbidden pairs, without the graph proof."""
from collections import Counter
from itertools import combinations, product


def require(ok, message):
    if not ok:
        raise ValueError(message)


# In order, the two groups of four and then the extra column U.
CONFLICTS = {(i, 4 + j) for i in range(4) for j in range(4) if i != j}
COLUMNS = range(9)
PAIRS = list(combinations(COLUMNS, 2))


def legal(row):
    return not any(row[i] and row[j] for i, j in CONFLICTS)


def observations(row):
    return frozenset((i, j, row[i], row[j]) for i, j in PAIRS)


def balanced(rows):
    return abs(sum(1 - 2 * r[8] for r in rows)) <= 1


def six():
    universe = list(product((0, 1), repeat=9))
    legal_rows = {r: observations(r) for r in universe if legal(r)}
    seen = set().union(*legal_rows.values())
    listed = {(i, j, a, b) for i, j in PAIRS for a, b in product((0, 1), repeat=2)
              if (a, b) != (1, 1) or (i, j) not in CONFLICTS}
    require((len(universe), len(legal_rows), len(seen)) == (512, 70, 132), "pool")
    require(seen == listed and all({r[i] for r in legal_rows} == {0, 1}
                                   for i in COLUMNS), "extendibility")
    counts = Counter((i, j) for i, j, a, b in seen)
    require(Counter(counts.values()) == {3: 12, 4: 24}, "reduced pairs")
    require([i for i in COLUMNS if all(i not in p or counts[p] == 4 for p in PAIRS)]
            == [8], "unique free column")
    # A reversed pair has exactly the same observations with both labels reversed.
    reverse = {(j, i, r[j], r[i]) for r in legal_rows for i, j in PAIRS}
    require(reverse == {(j, i, b, a) for i, j, a, b in listed}, "reversed pairs")

    def covers(rows):
        return all(r in legal_rows for r in rows) and (
            set().union(*(legal_rows[r] for r in rows)) == seen)

    marks = [(0, 1), (4, 5), (0, 4), (1, 5), (2, 6), (3, 7)]
    choices = [[r for r in legal_rows if r[i] and r[j]] for i, j in marks]
    require(list(map(len, choices)) == [8, 8, 2, 2, 2, 2], "mark counts")
    require(len(set().union(*map(set, choices))) == sum(map(len, choices)),
            "a row credited to two marks")
    # Each mark is required and no two share a row. Even with repeated rows,
    # a six-row answer has exactly one from each list, ordered here by mark.
    results = Counter()
    total = 0
    for rows in product(*choices):
        total += 1
        if covers(rows):
            results[sum(r[8] for r in rows)] += 1
    require(total == 1024 and results == {2: 1, 4: 1}, "six-row covers")
    print("512 rows, 70 legal, 132 required pairs, U uniquely free")
    print("1024 selections by mark, two covers with U weights 2 and 4")

    witness = [tuple(map(int, bits)) for bits in (
        "111100001", "000011111", "100010000", "010001000",
        "001000100", "000100010", "000000001")]
    require(covers(witness[:6]) and not balanced(witness[:6]), "ordinary six")
    require(covers(witness) and balanced(witness), "balanced seven")
    require(all(not (covers(s) and balanced(s)) for s in combinations(witness, 6)),
            "six of seven")
    require(not covers(witness[:5] + [witness[0]]), "missing repeated witness")
    require(not legal((1, 0, 0, 0, 0, 1, 0, 0, 0)), "disjoint ones")
    altered = witness[:5] + [witness[5][:-1] + (1,)]
    require(all(map(legal, altered)) and balanced(altered) and not covers(altered)
            and (3, 8, 1, 0) in seen - set().union(*(legal_rows[r] for r in altered)),
            "changed free value")


def small():
    # Each word is the projection on an ordered pair of binary columns.
    first = None
    for n in range(7):
        for word in product(range(4), repeat=n):
            if len(set(word)) < 4:
                continue
            ones = sum(x >> 1 for x in word)
            require(min(ones, n - ones) >= 2, "two occurrences of each bit")
            if abs(2 * ones - n) > 1:
                first = n
                break
        if first is not None:
            break
    require(first == 6, "first possible imbalance")
    # A lone column with no partner meets every vacuous pair demand.
    require(abs(sum(1 - 2 * bit for bit in (1, 1, 1))) > 1, "partner needed")
    print("balanced seven, missing mixed pair detected, first possible imbalance at six")


if __name__ == "__main__":
    six()
    small()
