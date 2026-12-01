"""Replay Petersen gap certificates without Lean or third-party packages."""

import json
from fractions import Fraction
from itertools import product
from math import ceil
from pathlib import Path
from time import perf_counter


def petersen(n, k):
    """Construct adjacency from the undirected physical edges."""
    assert 0 < 2 * k < n
    edges = []
    for i in range(n):
        edges.extend(((i, (i + 1) % n), (i, n + i), (n + i, n + (i + k) % n)))
    neighbors = [[] for _ in range(2 * n)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    assert all(len(set(row)) == len(row) == 3 for row in neighbors)
    return edges, neighbors


def gaps(neighbors, labels):
    result = []
    for u, v, w in neighbors:
        a, b, c = labels[u], labels[v], labels[w]
        result.append(max(a, b, c) - min(a, b, c))
    return result


def clash(graph, labels):
    edges, neighbors = graph
    colors = gaps(neighbors, labels)
    return next(((u, v) for u, v in edges if colors[u] == colors[v]), None)


def check_word(n, k, rows, alphabet="012"):
    assert len(rows) == 2
    assert all(isinstance(row, str) and len(row) == n and set(row) <= set(alphabet) for row in rows)
    conflict = clash(petersen(n, k), tuple(map(int, "".join(rows))))
    assert conflict is None, (n, k, conflict, rows)


def read_words():
    def unique_keys(pairs):
        result = dict(pairs)
        assert len(result) == len(pairs), "Duplicate certificate keys"
        return result

    source = Path(__file__).with_name("words.json")
    with source.open(encoding="utf-8") as stream:
        words = json.load(stream, object_pairs_hook=unique_keys)
    result = {}
    for key, rows in words.items():
        n, k, period = map(int, key.split(","))
        assert key == f"{n},{k},{period}"
        check_word(n, k, rows)
        result[n, k, period] = rows
    assert len(result) == 53
    return result


def middle_third(n, value):
    return n <= 3 * (value % n) <= 2 * n


def character(n, k):
    for q in range(n):
        if not (middle_third(n, q) and middle_third(n, k * q)):
            continue
        if middle_third(n, 3 * k * q):
            return q, "outer"
        if middle_third(n, 3 * q):
            return q, "inner"
    return None


def character_word(n, k, q, constant_rim):
    jumps = (1, k, 3 * (k if constant_rim == "outer" else 1))
    assert all(middle_third(n, q * jump) for jump in jumps)
    colors = [3 * (i * q % n) // n for i in range(n)]
    for jump in jumps:
        assert all(color != colors[(i + jump) % n] for i, color in enumerate(colors))
    varying = "".join(map(str, colors))
    return ("0" * n, varying) if constant_rim == "outer" else (varying, "0" * n)


def check_small_coverage(words):
    fallback = set()
    arithmetic = 0
    for n in range(3, 90):
        for k in range(1, (n + 1) // 2):
            if k == 2 or n == 2 * k + 1 or (n % 2 == 0 and k % 2 == 1):
                continue
            witness = character(n, k)
            if witness is None:
                fallback.add((n, k, 0))
            else:
                check_word(n, k, character_word(n, k, *witness))
                arithmetic += 1
    explicit = {key for key in words if key[1] != 2}
    assert fallback == explicit, (fallback - explicit, explicit - fallback)
    assert (arithmetic, len(fallback)) == (1282, 42)
    print(f"Orders below 90: {arithmetic} arithmetic labelings and {len(fallback)} explicit fallbacks")


def check_periods(words):
    periodic = {(n, k, p) for n, k, p in words if p}
    assert periodic == {(12, 2, 4), (13, 2, 4), (15, 2, 4), (18, 2, 4)}
    short = {n for n, k, p in words if k == 2 and p == 0}
    assert short == {5, 7, 8, 9, 10, 11, 14}
    # Each member of a progression receives the repeated initial four columns.
    extensions = 0
    for n, k, period in sorted(periodic):
        rows = words[n, k, period]
        assert all(row[:6] == row[period : period + 6] for row in rows)
        for r in (1, 2, 7, 23):
            check_word(n + r * period, k, tuple(row[:period] * r + row for row in rows))
            extensions += 1
    for n in range(5, 90):
        if n != 6:
            assert n in short or any(base <= n and (n - base) % p == 0 for base, _, p in periodic)
    # Alter a valid word and a periodic extension at a single label.
    for n, k, rows in [
        (5, 1, words[5, 1, 0]),
        (16, 2, tuple(row[:4] + row for row in words[12, 2, 4])),
    ]:
        labels = list(map(int, "".join(rows)))
        labels[0] = (labels[0] + 1) % 3
        assert clash(petersen(n, k), labels) is not None, (n, k)
    print(f"Step two: four period bases, {extensions} extensions, two altered words rejected")


def parity_point(lo, hi, parity):
    integer = ceil(lo)
    integer += (parity - integer) % 2
    assert lo <= integer <= hi, (lo, hi, parity)
    return integer


def odd_witness(n, k):
    """Independent interval construction for odd orders, excluding d=1."""
    assert n >= 90 and n % 2 == 1 and 2 * k + 1 < n
    if 3 * k <= n:
        assert k % 2 == 1
        return (n - 1) // 2, "inner"
    defect = n - 2 * k
    if defect == 3:
        lo, hi = Fraction(n, 3), Fraction(10 * n, 27)
        assert hi - lo >= 2
        return parity_point(lo, hi, 0), "outer"
    center = Fraction((defect - 1) * n, 2 * defect)
    radius = Fraction(n, 3 * defect)
    lo = max(Fraction(4 * n, 9), center - radius)
    hi = min(Fraction(5 * n, 9), center + radius)
    assert hi - lo >= 2
    # At the center d*q/2 is (d−1)*n/4. The chosen parity puts
    # (n−d)*q/2 at distance at most n/6 from the middle residue.
    return parity_point(lo, hi, 1 - (defect - 1) // 2), "inner"


def check_odd_intervals():
    assert all(middle_third(90, x) for x in (30, 60, -30, -60))
    assert not any(middle_third(90, x) for x in (29, 61))
    samples = 0
    for n in range(91, 223, 2):
        for k in range(1, (n - 1) // 2):
            if 3 * k <= n and k % 2 == 0:
                continue
            check_word(n, k, character_word(n, k, *odd_witness(n, k)))
            samples += 1
    print(f"Odd-order arithmetic: {samples} physical replays and exact closed-arc endpoint controls")


def check_exceptions():
    # Sundarrajan and Murugan, Proposition 3.9, label values shifted down by one.
    for n, k, rows, expected in [
        (3, 1, ("001", "130"), (1, 3, 0, 3, 1, 2)),
        (6, 2, ("000013", "301200"), (3, 0, 1, 2, 3, 1, 1, 2, 3, 0, 2, 3)),
    ]:
        graph = petersen(n, k)
        check_word(n, k, rows, "0123")
        assert tuple(gaps(graph[1], tuple(map(int, "".join(rows))))) == expected
        assert all(clash(graph, labels) is not None for labels in product(range(3), repeat=2 * n))
        print(f"P({n},{k}): published four-label witness verified; all {3 ** (2 * n)} three-label words rejected")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    start = perf_counter()
    words = read_words()
    print(f"Verified all {len(words)} explicit words")
    check_small_coverage(words)
    check_periods(words)
    check_odd_intervals()
    check_exceptions()
    print(f"Independent replay passed in {perf_counter() - start:.3f}s")


if __name__ == "__main__":
    main()
