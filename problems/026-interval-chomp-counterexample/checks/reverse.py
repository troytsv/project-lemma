"""Check the losing-position recurrence by prepending columns, as in PROOF.md."""
from functools import cache
import gzip
import json
from pathlib import Path


def tables():
    with gzip.open(Path(__file__).with_name("certificate.gz")) as f:
        data = [json.loads(line) for line in f]
    assert len(data) == 10
    assert sum(len(stage) for stages in data for stage in stages) == 28523
    edges = {}
    for k, stages in enumerate(data, 1):
        assert len(stages) == 41 and len(stages[0]) >= 2
        assert len(stages[15]) == len(stages[17])  # either stage may follow 14 or 16
        for j, rows in enumerate(stages):
            limit = len(stages[j + 1]) if j < 40 else 2
            for row in rows:
                assert len(row) == 4 and all(type(y) is int and 0 <= y < limit for y in row)
            for h in range(4):
                edges[k, j, k + h] = tuple(1 << row[h] for row in rows)
    return edges


def opening(edges):
    def read(u, start, word):
        for j, h in enumerate(word, start):
            u = edges[10, j, 10 + h][u].bit_length() - 1
        return u

    assert read(1, 0, [2] * 15) == 171
    assert read(171, 15, [2]) == 176
    assert read(176, 16, [2]) == 171
    assert read(171, 17, [2] * 11 + [3] * 5 + [0] + [1] * 7) == 1


def verify(edges, k):
    # A record contains the domain summary, the parent mask, then one
    # vector (R_0,...,R_5,B_0,...,B_5) per attack row. Mask 2 means {1}.
    rows = range(1, k + 3)
    empty = ((0,) * 6, -1, False)
    records = {(empty, 2) + ((2,) * 6 + (0,) * 6,) * len(rows)}

    def prepend(j, suffixes):
        @cache
        def inverse(r, height, mask):
            if not mask:
                return 0
            return sum(1 << i for i, bit in enumerate(edges[r, j, height]) if bit & mask)

        @cache
        def attacks(q, height, masks):
            r = min(k, q)

            def pull(cap, mask):
                return inverse(r, min(height, cap), mask)

            # Attack to the left. Relax the right cap on the last e columns.
            right = tuple(pull(q + 1 + (j >= 41 - e), masks[e]) for e in range(6))
            # Attack here. Only the first five columns can produce a wrap.
            legal = q < height and (q > 1 or j <= 35)
            here = inverse(r, q, masks[max(0, 5 - j)]) if legal else 0
            # Attack farther right. Old distance 4 becomes 5, but an old
            # distance >= 5 becomes >= 6 and now uses the lower cap.
            near = tuple(pull(q + 3, m) for m in masks[6:11])
            far = near[4] | pull(q + 2, masks[11])
            return right + (here,) + near[:4] + (far,)

        @cache
        def letters(summary):
            high, last, hit = summary
            out = []
            for h in range(4):
                if k == 1 and j > 35 and h == 0:
                    continue
                if high[max(0, 5 - j)] > h + 1 or (last == 5 and h == 3):
                    continue
                maxima = tuple(max(v, h) if j < 41 - e else v for e, v in enumerate(high))
                zero = min(5, last + 1) if last >= 0 else (0 if h == 0 else -1)
                found = hit or (h == 0 and (k < 10 or j <= 33))
                out.append((k + h, (maxima, zero, found)))
            return out

        new = set()
        for record in suffixes:
            for height, summary in letters(record[0]):
                parent = inverse(k, height, record[1])
                children = tuple(attacks(q, height, record[q + 1]) for q in rows)
                new.add((summary, parent) + children)
        return new

    for j in range(40, 16, -1):
        records = prepend(j, records)
    sizes = [len(records)]
    pending = records
    while pending:
        pending = prepend(15, prepend(16, pending)) - records
        sizes.append(len(pending))
        records.update(pending)
    for j in range(14, -1, -1):
        records = prepend(j, records)

    counts = [0, 0]
    for record in records:
        if not record[0][2]:  # no zero in the required range
            continue
        accepted = bool(record[1] & 2)
        option = any(m & 2 for vector in record[2:] for m in vector[6:])
        assert accepted != option, (k, record)
        counts[accepted] += 1
    return sizes, counts


# First suffix count, increments up to and including closure, then final
# counts for rejected and accepted records. These are checked after saturation.
EXPECTED = [
    ([923, 0], [474, 43]),
    ([21913, 6, 0], [1092, 72]),
    ([31927, 235, 0], [658, 21]),
    ([24394, 27, 1, 0], [917, 74]),
    ([35793, 0], [751, 25]),
    ([26684, 218, 62, 0], [644, 6]),
    ([2805, 21, 10, 0], [401, 12]),
    ([9182, 3, 0], [1373, 61]),
    ([63596, 0], [1440, 72]),
    ([35559, 501, 305, 142, 3, 0], [685, 5]),
]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    edges = tables()
    opening(edges)
    print("Opening 11a-8, cycle 171 -> 176 -> 171", flush=True)
    for k in range(1, 11):
        result = verify(edges, k)
        print(k, *result, flush=True)
        assert result == EXPECTED[k - 1]
