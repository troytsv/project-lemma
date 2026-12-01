"""Construct Latin rectangles as ordinary rows and test the bounds using integers."""
from itertools import combinations

BLOCKS = (6, 1, 8, 3, 4, 5, 0, 7, 2)


def rectangle(n, width, extra):
    # Place each symbol into its second-row column, then append the cyclic padding.
    second = [None] * n
    for i, target in enumerate(BLOCKS):
        for x in range(width):
            adjacent = x + 1 if x % 2 == 0 else x - 1
            second[target * width + adjacent] = i * width + x
    base = n - extra
    for x in range(extra):
        second[base + (x + 1) % extra] = base + x
    assert sorted(second) == list(range(n))
    assert all(symbol != column for column, symbol in enumerate(second))
    return second


def check(n, width, extra, error):
    row = rectangle(n, width, extra)
    # First-row columns equal symbol names. Enumerate pairs in second-row order.
    triple = sum(abs(3 * (j - i + abs(row[i] - row[j])) - 2 * (n + 1))
                 for i, j in combinations(range(n), 2))
    assert 2187 * triple <= 3 * 256 * n**3 + 3 * 2187 * error * n**2
    return triple


if __name__ == "__main__":
    for offset, expected in [(0, 174), (1, 164)]:
        total = sum(abs(abs(i - j + offset) + abs(BLOCKS[i] - BLOCKS[j] + offset) - 6)
                    for i in range(9) for j in range(9))
        assert total == expected
    for m in range(1, 17):
        check(18 * m, 2 * m, 0, 2)
    for n in range(20, 221):
        width = 2 * ((n - 2) // 18)
        check(n, width, n - 9 * width, 53)
    print("PASS endpoint sums 174 and 164, 16 multiples of 18 and all 201 sizes from 20 to 220")
