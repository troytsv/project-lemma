"""Forward check of the losing-position recurrence, independent of reverse.py."""
import gzip
import json
from pathlib import Path


def read():
    with gzip.open(Path(__file__).with_name("certificate.gz")) as f:
        tables = [None] + [json.loads(line) for line in f]
    assert len(tables) == 11
    for layers in tables[1:]:
        assert len(layers) == 41
        for j, table in enumerate(layers):
            n = len(layers[j + 1]) if j < 40 else 2
            assert len(table) >= 2 and table[0] == [0] * 4
            for row in table:
                assert len(row) == 4 and all(type(x) is int and 0 <= x < n for x in row)
        assert len(layers[15]) == len(layers[17])
    return tables


def domain(k, j, state, h):
    # mins[i] is the least earlier letter at positions >= i (default 3).
    # The earliest 3 rules out a 0 six or more positions later.
    mins, age = state
    if h > mins[0] + 2 or h > mins[max(0, j - 35)] + 1:
        return None
    if h == 0 and (age == 5 or k == 1 and j >= 36):
        return None
    if k == 10 and j == 34 and mins[0]:
        return None
    new = tuple(min(t, h) if j >= i else t for i, t in enumerate(mins))
    age = min(5, age + 1) if age >= 0 else (0 if h == 3 else -1)
    if age == 5 and new[0] > 0:  # no possible zero left
        return None
    return new, age


def move(k, j, d, table, state, h):
    # Attack at row k+d. The child's minimum is k+m.
    m = min(0, d)
    pre, special, post = state
    z = h - m
    u = min(z, d - m + 2)
    v = min(z, d - m + 3)
    # Before the attack, pre[i] relaxes the cap on the last i letters.
    prefix = (table[pre[0]][u],) + tuple(table[b][v] for b in pre[:5])
    hit = table[pre[5]][d - m] if d < h and (k + d > 1 or j < 36) else 0
    # After the attack only columns 0..4 need individual wrap information.
    extra = tuple((i, table[b][min(z, d - m + 1 + (j >= 36 + i))]) for i, b in special)
    extra = tuple((i, b) for i, b in extra if b)
    if j < 5:
        if hit:
            extra += ((j, hit),)
        hit = 0
    new = {table[b][min(z, d - m + 1)] for b in post}
    new.add(hit)
    new.discard(0)
    return prefix, extra, tuple(sorted(new))


# A reached tuple holds the domain summary, parent state and one move
# summary for each d. Assign local IDs so each component update runs once.
def pack(records):
    ids = [{} for _ in next(iter(records))]
    cur = {tuple(t.setdefault(s, len(t)) for t, s in zip(ids, z)) for z in records}
    return cur, [list(t) for t in ids]


def unpack(reach):
    cur, ids = reach
    return {tuple(s[t] for s, t in zip(ids, z)) for z in cur}


def step(tables, k, ds, j, reach):
    cur, ids = reach
    new = [{} for _ in ids]

    def update(i, u, h):
        if i == 0:
            return domain(k, j, u, h)
        if i == 1:
            return tables[k][j][u][h]
        d = ds[i - 2]
        return move(k, j, d, tables[k + min(0, d)][j], u, h)

    def intern(i, b):
        return new[i].setdefault(b, len(new[i])) if b is not None else -1

    transitions = []
    for i, states in enumerate(ids):
        active = {row[i] for row in cur}
        transitions.append({
            b: tuple(intern(i, update(i, states[b], h)) for h in range(4))
            for b in active
        })
    out = set()
    for key in cur:
        choices = [x[y] for x, y in zip(transitions, key)]
        for result in zip(*choices):  # every component reads the same letter
            if result[0] >= 0:
                out.add(result)
    return out, [list(t) for t in new]


def check(tables, k):
    # Lower rows q <= k-3 give full opening words, checked separately below.
    ds = range(max(1 - k, -2), 3)
    start = (((3,) * 6, -1), 1) + (((1,) * 6, (), ()),) * len(ds)

    def block(records, begin, end):
        reach = pack(records)
        for j in range(begin, end):
            reach = step(tables, k, ds, j, reach)
        return unpack(reach)

    reached = block({start}, 0, 15)
    sizes = [len(reached)]
    while True:
        extra = block(reached, 15, 17) - reached
        sizes.append(len(extra))
        if not extra:
            break
        reached.update(extra)
    counts = [0, 0]
    for (mins, age), p, *children in block(reached, 17, 41):
        if mins[0] != 0:
            continue
        win = any(s or t for _, s, t in children)
        assert bool(p) != win, (k, p, children)
        counts[p] += 1
    return sizes, counts


def openings(tables, k):
    # A full opening has an arbitrary prefix of 2s, five 3s, a 0, then 1s.
    # Earlier attacks have fewer 3s and a matching wrap. The tag singles
    # out the proposed opening at stage 33. A wrap index of 5 means none.
    def advance(records, begin, end):
        for j in range(begin, end):
            out = set()
            table = tables[k][j]
            for u, left, wrap, tag in records:
                if left == 6:  # can still read 2s or start the five 3s
                    out.add((table[u][2], 6, 5, 0))
                    out.add((table[u][3], 4, 5, 0))
                elif left > 0:  # this many 3s left
                    out.add((table[u][3], left - 1, wrap, 0))
                elif left < 0:  # already played
                    out.add((table[u][1 + (j >= 36 + wrap)], -1, wrap, tag))
                elif k != 1 or j < 36:
                    out.add((table[u][0], -1, wrap, int(k == 10 and j == 33)))
            records = out
        return records

    start = {(1, i, i, 0) for i in range(5)} | {(1, 6, 5, 0)}
    reached = advance(start, 0, 15)
    while True:
        extra = advance(reached, 15, 17) - reached
        if not extra:
            break
        reached.update(extra)
    final = advance(reached, 17, 41)
    values = {(u, tag) for u, left, wrap, tag in final if left == -1}
    assert values == ({(0, 0), (1, 1)} if k == 10 else {(0, 0)}), (k, values)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    tables = read()
    for k in range(1, 11):
        openings(tables, k)
    print("Opening words checked", flush=True)
    for k in range(1, 11):
        print(k, *check(tables, k), flush=True)
