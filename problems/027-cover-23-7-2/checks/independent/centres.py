"""Point patterns through a busiest block in the four-occurrence rows."""


def components(n, low=''):
    if n == 0:
        yield ()
    for size in range(1, n + 1):
        for k in ('P' + ('C' if size >= 2 else '') + ('T' if size == 3 else '')):
            part = k + str(size)
            if part >= low:
                for t in components(n - size, part):
                    yield (part, *t)


def starter(parts):
    columns = []
    base = 0
    for part in parts:
        n = int(part[1])
        if part == 'T3':
            columns.append(7 << base)
        else:
            columns.extend(3 << (base + j) for j in range(n - 1))
            if part[0] == 'C':
                columns.append((1 + (1 << (n - 1))) << base)
        base += n
    for j in range(base):
        count = sum((b >> j) & 1 for b in columns)
        assert count <= 2
        columns.extend([1 << j] * (3 - count))
    if len(columns) > 14:
        return
    columns = sorted(columns + [0] * (14 - len(columns)))
    rows = tuple((1 << 14) + sum(1 << i for i, c in enumerate(columns) if c >> j & 1) for j in range(base))
    assert all(x.bit_count() == 4 and sum((y & x).bit_count() - 1 for y in rows if y != x) <= 2 for x in rows)
    return rows


def starters():
    for d in range(4, 8):
        for shape in components(d):
            r = starter(shape)
            if r:
                yield '.'.join(shape), r


if __name__ == '__main__':
    for i, (s, r) in enumerate(starters()):
        print(i, s, len(r), *r)
