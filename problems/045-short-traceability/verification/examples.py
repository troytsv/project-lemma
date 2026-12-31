"""Direct checks of the short words in the article. Python 3.11+, standard library."""
from functools import lru_cache
from itertools import combinations, product


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def words(text):
    return tuple(tuple(map(int, row)) for row in text.split())


def score(x, z):
    return sum(a == b for a, b in zip(x, z, strict=True))


def markings(code):
    # Each entry of the result lists positions shared by a different row.
    return tuple(tuple(i for i, a in enumerate(x)
                       if any(y != x and y[i] == a for y in code))
                 for x in code)


def columns(code):
    n = len(code[0])
    check(all(len(x) == n for x in code) and len(set(code)) == len(code), "malformed rows")
    counts = [len(set(col)) for col in zip(*code, strict=True)]
    return [i for i, r in enumerate(counts) if r == 1], max(counts) < len(code)


def inspect(code, t):
    """Visit each coalition and each distinct descendant of that coalition."""
    columns(code)

    @lru_cache(maxsize=4096)
    def scores(z):
        return tuple(score(x, z) for x in code)

    total = ties = losses = 0
    for k in range(1, min(t, len(code)) + 1):
        for team in combinations(range(len(code)), k):
            letters = [sorted(set(col)) for col in zip(*(code[j] for j in team), strict=True)]
            outsiders = [i for i in range(len(code)) if i not in team]
            for z in product(*letters):
                total += 1
                values = scores(z)
                best = max(values[i] for i in team)
                outside = max((values[i] for i in outsiders), default=-1)
                ties += outside == best
                losses += outside > best
    scores.cache_clear()
    return total, ties, losses


def traced(code, t, expected=None):
    total, ties, losses = inspect(code, t)
    check(total > 0 and ties == losses == 0, ("failed strict comparison", total, ties, losses))
    check(expected is None or total == expected, ("case count", total, expected))
    return total


def witness(code, t, team, outsider, target, expected):
    z = words(target)[0]
    check(0 < len(set(team)) == len(team) <= t and outsider not in team, "coalition")
    check(all(a in {code[i][j] for i in team} for j, a in enumerate(z)), "not supplied")
    values = tuple(score(code[i], z) for i in (*team, outsider))
    check(values == expected, ("wrong scores", target, values))
    return values[-1] >= max(values[:-1])


def bound(j, q):
    return max(q, q - 1 + (q - 1) // j)


def grouped(j, q):
    h, b = divmod(q - 1, j)
    if h < 2:
        return tuple((i,) * (j + 1) for i in range(q))

    def entry(i, col):
        if col*h <= i < (col+1)*h:
            return 0
        return i + 1 if i < col*h else i + 1 - h

    return tuple(tuple(entry(i, col) for col in range(j + 1))
                 for i in range((j + 1)*h + b))


def constructions():
    check(traced(grouped(3, 1), 3) == 1, "unary case")
    data = ((5, 5, 5, 975, 2755), (6, 6, 6, 1866, 5346),
            (7, 8, 7, 4312, 9184), (8, 9, 8, 6601, 14512),
            (9, 10, 10, 9554, 27290), (10, 12, 11, 15660, 38141))
    for q, any_size, free_size, left, right in data:
        short = grouped(3, q)
        full = tuple((q - 1,) + v for v in short)
        free = grouped(4, q)
        check(len(full) == bound(3, q) == any_size, "unrestricted size")
        check(len(free) == bound(4, q) == free_size, "restricted size")
        check(columns(full)[0] == [0] and columns(free)[0] == [], "constant columns")
        check(all(0 <= a < q for row in (*full, *free) for a in row), "alphabet")
        check(all(len(m) <= 1 for m in (*markings(short), *markings(free))), "extra mark")
        k, s = divmod(q - 1, 3)
        check((k >= 2 and s < k) == (any_size > free_size), "forcing decision")
        check(traced(short, 3) == traced(full, 3, left), "constant prefix")
        traced(free, 3, right)
        print(f"q={q}, sizes {any_size} and {free_size}, coalition/descendant counts {left}, {right}")

    pairs = words("01111 02222 10333 20444 33055 44066 55507 66608 77770 88880")
    check(grouped(4, 9) == pairs and grouped(4, 10) == pairs + words("99999"), "last row")
    check(full == words("90111 90222 90333 91044 92055 93066 94407 95508 96609 97770 98880 99990"),
          "twelve words")
    check(not witness(full, 3, (0, 3, 4), 2, "90145", (3, 2, 2, 2)), "original")
    bad = words("00111") + full[1:]
    check(columns(bad) == ([], True) and max(map(len, markings(bad))) == 2, "altered columns")
    check(witness(bad, 3, (0, 3, 4), 2, "90145", (2, 2, 2, 2)), "changed prefix")
    total, ties, losses = inspect(bad, 3)
    check(total == 19492 and ties > 0 and losses == 0, "weak comparison")
    print(f"90111 to 00111 gives {ties} ties in {total} tests and no strict outsider victory")


def table_and_controls():
    code = words("00000 01111 10122 02233 33344 44444")
    check(columns(code) == ([], True), "table repetitions")
    check(markings(code) == ((0, 1), (0, 2), (1, 2), (0,), (3, 4), (3, 4)), "bold entries")
    z = tuple(code[x][i] for i, x in enumerate((1, 2, 3, 1, 2)))
    check(z == (0, 0, 2, 1, 2) and tuple(score(x, z) for x in code) == (2, 2, 2, 2, 0, 0),
          "table suppliers")
    check(witness(code, 3, (1, 2, 3), 0, "00212", (2, 2, 2, 2)), "table tie")
    neighbor = code[:3] + words("02133") + code[4:]
    check(not witness(neighbor, 3, (1, 2, 3), 0, "00112", (3, 3, 2, 2)), "local repair")
    check(2 in markings(neighbor)[3], "new mark")

    small = words("0111 0222 1033 2044 3305 4406 5550 6660")
    traced(small, 3)
    small_bad = small[:2] + words("0033") + small[3:]
    check(witness(small_bad, 3, (0, 3, 5), 2, "0006", (1, 1, 2, 2)), "first length")

    sample = words("00000 00111 01222 02233 03344 04445 05556 06666")
    traced(sample, 3)
    changed = sample[:2] + words("11222") + sample[3:]
    check(not witness(sample, 3, (1, 2, 4), 0, "00322", (2, 3, 2, 2)), "weak control")
    check(witness(changed, 3, (1, 2, 4), 0, "00322", (2, 2, 2, 2)), "weak tie")
    _, ties, losses = inspect(changed, 3)
    check(ties > 0 and losses == 0, "weak tracing is insufficient")
    print("Table marks, prescribed letters and strict comparisons passed")


def exceptions():
    ipp = words("001 100 200")
    check(len({x[0] for x in ipp}) == 3 and witness(ipp, 2, (0, 1), 2, "000", (2, 2, 2)), "IPP")
    fan = words("00000 00001 00002 00003")
    traced(fan, 4)
    check(columns(fan)[1] is False and all(len(m) == 4 for m in markings(fan)), "injective success")
    mixed = words("00000 00111 11002")
    check(len({x[-1] for x in mixed}) == 3 and
          witness(mixed, 3, (1, 2), 0, "00001", (3, 2, 4)), "injective failure")
    code = tuple((a, b, (a+b) % 3, (a+2*b) % 3) for a, b in product(range(3), repeat=2))
    check(len(code) == 9 > bound(2, 3) == 3 and columns(code) == ([], True), "strength two")
    check(all(score(x, y) == 1 for x, y in combinations(code, 2)), "ternary pairs")
    check(all(len(m) == 4 for m in markings(code)), "ternary marks")
    traced(code, 2, 297)
    check(witness(code, 3, (0, 1, 2), 3, "0011", (2, 2, 2, 3)), "ternary outsider")
    cases, _, losses = inspect(code, 3)
    check(cases == 2349 and losses > 0, "strength three")
    print("Injective-column controls and all 297 strength-two ternary tests passed")


def main():
    table_and_controls()
    exceptions()
    constructions()
    print("PASS 045 word checks")


if __name__ == "__main__":
    main()
