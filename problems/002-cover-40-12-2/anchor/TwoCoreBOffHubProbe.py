"""Bound the off-hub singleton family for the five marks of geometry B."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations
import json
from time import process_time

MARKS = (195, 269, 534, 1066, 2097)
CONTROL = (92, 228, 420, 1424, 2696, 3204, 4248, 8344)
POOL = tuple(sorted(sum(1 << i for i in J) for J in combinations(range(2, 15), 4)
                    if all(any(r >> i & 1 for i in J) for r in MARKS)))


@lru_cache(maxsize=None)
def hit(a, b):
    return (a & b).bit_count()


def charge(a, rows):
    return sum(hit(a, r) - 1 for r in rows)


def geometry(rows, light):
    for a in rows:
        if not all(hit(a, b) for b in rows) or charge(a, rows) > 8:
            return False
        if sum(hit(a, b) == 3 for b in rows) > 1:
            return False
    if not light:
        return True
    for a, b in combinations(rows, 2):
        common = a & b
        if common.bit_count() != 3:
            continue
        a ^= common
        b ^= common
        if any(t & (a | b) == a | b for t in rows):
            return False
        if any(sum(bool(t & v) for t in rows) > 4 for v in (a, b)):
            return False
    return True


def extension_test(rows, light):
    rooms = tuple(8 - charge(a, rows) for a in rows)
    used = [False] * len(rows)
    columns = []
    for i, j in combinations(range(len(rows)), 2):
        if hit(rows[i], rows[j]) != 3:
            continue
        used[i] = used[j] = True
        if light:
            common = rows[i] & rows[j]
            a, b = rows[i] ^ common, rows[j] ^ common
            columns.append((a, b, sum(bool(t & a) for t in rows), sum(bool(t & b) for t in rows)))

    def fits(m):
        costs = tuple(hit(a, m) - 1 for a in rows)
        if any(e < 0 or e > room for e, room in zip(costs, rooms)) or sum(costs) > 5:
            return False
        partners = [i for i, e in enumerate(costs) if e == 2]
        if len(partners) > 1 or any(used[i] for i in partners):
            return False
        if not light:
            return True
        for a, b, a_load, b_load in columns:
            if m & a and (m & b or a_load == 4) or m & b and b_load == 4:
                return False
        if partners:
            r = rows[partners[0]]
            common = r & m
            a, b = r ^ common, m ^ common
            if any(t & (a | b) == a | b for t in rows):
                return False
            if sum(bool(t & a) for t in rows) > 4 or sum(bool(t & b) for t in rows) >= 4:
                return False
        return True

    return fits

def search(need, light, seconds):
    started = process_time()
    nodes = 0

    def visit(rows, available, remaining):
        nonlocal nodes
        nodes += 1
        if nodes % 256 == 0 and process_time() - started >= seconds:
            raise TimeoutError
        if remaining == 0:
            return rows
        if len(available) < remaining:
            return None
        for a in rows:
            room = 8 - charge(a, rows)
            # If charging every future nonfree row once already exceeds the
            # budget, a continuation is impossible.
            if sum(hit(a, b) == 1 for b in available) + room < remaining:
                return None
        for i, m in enumerate(available):
            if len(available) - i < remaining:
                break
            extended = (*rows, m)
            fits = extension_test(extended, light)
            tail = tuple(n for n in available[i + 1:] if fits(n))
            found = visit(extended, tail, remaining - 1)
            if found is not None:
                return found
        return None

    try:
        found = visit(MARKS, tuple(filter(extension_test(MARKS, light), POOL)), need)
        status = "survived" if found else "excluded"
    except TimeoutError:
        found, status = None, "cpu-limit"
    if found:
        assert len(found) == len(MARKS) + need and geometry(found, light)
    return dict(need=need, light=light, status=status, found=found, nodes=nodes,
                pool=len(POOL), cpu=process_time() - started)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=float, default=15)
    args = parser.parse_args()
    if not 0 < args.seconds <= 30:
        parser.error("choose a CPU budget in (0,30] seconds")
    assert len(POOL) == 54 and geometry((*MARKS, *CONTROL), True)
    for light in (True, False):
        print(json.dumps(search(9, light, args.seconds)), flush=True)
