"""Construct the printed words and check max-minus-min on every edge of P(n,4)."""

EXCEPTIONAL = {
    9: ("222212122", "102022212"),
    12: ("122020210202", "212122102220"),
    17: ("21011011002101111", "12112102111110120"),
}
SEEDS = (18, 20, 21, 24, 32)
A, B = "01012", "012"


def labels(n):
    if n < 9:
        raise ValueError("P(n,4) requires n >= 9")
    if n in EXCEPTIONAL:
        return EXCEPTIONAL[n]
    t = 2*n % 5
    s, rem = divmod(n - 3*t, 5)
    assert rem == 0 and s >= 1
    if t == 4:
        assert s >= 2
        inner = A*(s-1) + B + A + B*3
    else:
        inner = A*s + B*t
    return "0"*n, inner


def proper(n, rows):
    assert all(len(row) == n and set(row) <= set("012") for row in rows)
    colors = [int(c) for row in rows for c in row]
    adjacency = [set() for _ in colors]
    for i in range(n):
        edges = [(i, (i+1) % n), (i, n+i), (n+i, n+(i+4) % n)]
        for x, y in edges:
            adjacency[x].add(y)
            adjacency[y].add(x)
    assert all(len(neighbors) == 3 for neighbors in adjacency)
    gaps = [max(colors[j] for j in neighbors) - min(colors[j] for j in neighbors)
            for neighbors in adjacency]
    return all(gaps[x] != gaps[y] for x, neighbors in enumerate(adjacency) for y in neighbors)


def check():
    orders = [*range(9, 513), 997, 1000, 10007]
    for n in orders:
        assert proper(n, labels(n)), n
    for n in SEEDS:
        rim, inner = labels(n)
        assert inner[:12] == inner[5:17]
        for repeats in (1, 2, 9, 37):
            assert (rim[:5]*repeats + rim, inner[:5]*repeats + inner) == labels(n+5*repeats)
    assert not proper(9, ("0"*9, "0"*9))
    rim, inner = labels(21)
    assert not proper(21, (rim, inner[:1] + inner[0] + inner[2:]))
    print(f"All edges passed for {len(orders)} orders, including all orders 9 through 512.")
    print("Five insertion seeds, twenty extensions and two negative controls passed.")


if __name__ == "__main__":
    check()
