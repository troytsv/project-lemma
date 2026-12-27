"""Check literal leaper lists against the board and the order of their visits."""

from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
POINT = r"\(\s*([0-9]+)\s*,\s*([0-9]+)\s*\)"


def require(condition, label):
    if not condition:
        raise ValueError(label)


def read_list(source, name, expected):
    filename = source.name
    label = f"{filename}/{name}"
    arrays = re.findall(
        rf"^def {name} \(i : Fin ([0-9]+)\) : Cell ([0-9]+) ([0-9]+) :=\s*"
        r"let v : Array \(Cell \2 \3\) :=\s*#\[([^\[\]]*)\]",
        source.read_text(encoding="utf-8"),
        re.MULTILINE,
    )
    require(len(arrays) == 1, f"{label}: expected one literal coordinate array")
    size, height, width, body = arrays[0]
    require(tuple(map(int, (size, height, width))) == expected, f"{label}: declaration dimensions")
    require(re.fullmatch(rf"\s*{POINT}(?:\s*,\s*{POINT})*\s*,?\s*", body),
            f"{label}: coordinate literal syntax")
    visits = [(int(row), int(column)) for row, column in re.findall(POINT, body)]
    require(len(visits) == int(size), f"{label}: literal visit count")
    return visits


def gap(tail, head):
    return abs(tail[0] - head[0]), abs(tail[1] - head[1])


def leaps(r, tail, head):
    return gap(tail, head) in ((r, r + 1), (r + 1, r))


def middle(r, square):
    return r <= square[0] <= 2 * r


def check_walk(visits, r, width, label, *, closes, distinct=True):
    require(all(0 <= row <= 3 * r and 0 <= col < width for row, col in visits),
            f"{label}: square outside the board")
    require((len(set(visits)) == len(visits)) == distinct, f"{label}: distinctness")
    for k, (a, b) in enumerate(zip(visits, visits[1:]), 1):
        require(leaps(r, a, b), f"{label}: illegal step after visit {k}, {a} to {b}")
    if closes is not None:
        require((len(visits) >= 3 and leaps(r, visits[-1], visits[0])) == closes,
                f"{label}: unexpected closing step {visits[-1]} to {visits[0]}")


def linked(visits, a, b, *, closes):
    distance = abs(visits.index(a) - visits.index(b))
    return distance == 1 or (closes and distance == len(visits) - 1)


def check_nineteen():
    source = HERE / "Nineteen.lean"
    r, width = 4, 19
    first = read_list(source, "first", (96, 13, width))
    second = read_list(source, "second", (94, 13, width))
    closed = read_list(source, "closed", (188, 13, width))
    band = {(row, col) for row in range(r, 2 * r + 1) for col in range(width)}
    contacts = (((4, 0), (9, 4)), ((5, 0), (10, 4)))

    def tone(square):
        return (sum(square) + r) % 2

    loops = (first, second)
    for family, visits in enumerate(loops):
        check_walk(visits, r, width, f"19-column family {family}", closes=True)
        require(all((tone(square) + int(square not in band)) % 2 == family for square in visits),
                f"19-column family {family}: incorrect family")
        require(set(visits) & band == {square for square in band if tone(square) == family},
                f"19-column family {family}: incorrect middle coverage")
        a, b = contacts[family]
        require(linked(visits, a, b, closes=True), f"19-column family {family}: missing contact")

    check_walk(closed, r, width, "19-column joined cycle", closes=True)
    together = set(first) | set(second)
    require(set(first).isdisjoint(second), "19-column family cycles overlap")
    require(set(closed) <= together and together - set(closed) <= together - band,
            "19-column joined cycle: wrong deleted squares")
    require(band <= set(closed), "19-column joined cycle: missing middle squares")
    require(all(linked(closed, a, b, closes=True) for a, b in contacts),
            "19-column joined cycle: missing contact")
    cycle_steps = zip(closed, closed[1:] + closed[:1])
    require(sum(a in band and b in band for a, b in cycle_steps) == 2,
            "19-column joined cycle: expected two middle-to-middle jumps")

    departures = {0: set(), 1: set()}
    expected = {((4, 0), (8, 5)): 96, ((4, 1), (8, 6)): 94, ((8, 5), (4, 0)): 94}
    tested = 0
    for a in sorted(band):
        for b in sorted(band):
            if not leaps(r, a, b):
                continue
            start, finish = loops[tone(a)], loops[tone(b)]
            i, j = start.index(a), finish.index(b)
            # Open the first cycle just after a and the second just before b.
            visits = start[i + 1:] + start[:i + 1] + finish[j:] + finish[:j]
            check_walk(visits, r, width, f"19-column path {a} to {b}", closes=None)
            require(len(visits) == 190 and visits[0] not in band and visits[-1] not in band,
                    f"19-column path {a} to {b}: length or exterior endpoints")
            middle_steps = [(k, x, y) for k, (x, y) in enumerate(zip(visits, visits[1:]), 1)
                            if x in band and y in band]
            require(len(middle_steps) == 1, f"19-column path {a} to {b}: unique middle jump")
            k, x, y = middle_steps[0]
            require((x, y) == (a, b) and {x[0], y[0]} == {4, 8} and gap(x, y) == (4, 5),
                    f"19-column path {a} to {b}: ordered physical jump")
            # Keep row direction fixed in the first two examples.
            if (a, b) in expected:
                require(k == expected[a, b] and visits[k-1:k+1] == [a, b] and k != 95,
                        "19-column directed departure and parity")
            departures[tone(a)].add(k)
            tested += 1
    require(tested == 56 and departures == {0: {96}, 1: {94}},
            "19-column paths: expected all 56 orders at visits 96/94; visit 95 is excluded")
    print("PASS 13x19: family cycles 96/94, joined cycle 188, all 56 ordered 190-visit paths depart at 96/94 (never 95)")


def check_wrap():
    good = read_list(HERE / "Wrap.lean", "good", (118, 10, 15))
    other = good[:59] + good[59:][::-1]
    check_walk(good, 3, 15, "15-column closing order", closes=True)
    check_walk(other, 3, 15, "15-column reversed second chain", closes=False)
    require(other[0] == (3, 2) and other[-1] == (6, 14) and gap(other[-1], other[0]) == (3, 12),
            "15-column reversed second chain: incorrect failed closure")
    require(good[58:60] == [(3, 10), (6, 14)] and other[58:60] == [(3, 10), (6, 6)],
            "15-column paths: incorrect chain junction")
    contacts = (((5, 0), (1, 3)), ((4, 0), (8, 3)))
    require(all(linked(visits, a, b, closes=False) for visits in (good, other) for a, b in contacts),
            "15-column paths: missing prescribed contact")
    print("PASS 10x15 both orders retain 118 distinct visits and both contacts, reversal breaks closure")


def check_contacts():
    loop = read_list(HERE / "Contacts.lean", "loop", (14, 10, 13))
    rotated = loop[6:] + loop[:6]
    short = rotated[:9]
    repeated = loop + loop[:1]
    check_walk(loop, 3, 13, "13-column contact cycle", closes=True)
    check_walk(short, 3, 13, "13-column contact path", closes=False)
    check_walk(repeated, 3, 13, "13-column appended visit", closes=None, distinct=False)
    require(len(set(repeated)) == 14 and repeated[0] == repeated[-1],
            "13-column appended visit: expected only the repeated start")
    a, b = (3, 0), (7, 3)
    c, d = (6, 0), (2, 3)
    check_walk([a, b], 3, 13, "two distinct visits", closes=False)
    require(not leaps(3, (0, 0), (7, 4)), "ordinary distance cannot wrap around")
    require(linked(loop, a, b, closes=True) and not linked(loop, a, b, closes=False),
            "13-column contact cycle: expected first contact only at closure")
    require(linked(loop, c, d, closes=False), "13-column contact cycle: missing second contact")
    require(linked(short, a, b, closes=False) and linked(short, c, d, closes=False),
            "13-column contact path: both contacts must be consecutive")
    print("PASS 10x13: 14-visit cycle, 9-visit path, wrap-only contact, and repeated 15th visit rejected")


if __name__ == "__main__":
    check_nineteen()
    check_wrap()
    check_contacts()
