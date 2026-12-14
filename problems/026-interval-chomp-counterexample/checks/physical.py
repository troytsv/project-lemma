"""Test the strategy on integer bit sets. No column cap calculation."""
from functools import lru_cache
import gzip
import json
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent


def bits(mask):
    while mask:
        v = mask & -mask
        yield v.bit_length() - 1
        mask -= v


def test(a, tables):
    first = 11 * a - 8
    bound = first + 4 * a + 2
    semigroup = 1  # bit zero
    for i in range(bound):
        if (semigroup >> i) & 1:
            for g in range(a, 2 * a - 5):
                if i + g < bound:
                    semigroup |= 1 << (i + g)
    assert all((semigroup >> i) & 1 for i in range(2 * a, bound))
    positive = semigroup - 1
    start = positive & ~(semigroup << first)
    assert start.bit_count() == first - 1 and start.bit_length() == first + 2 * a
    cols = [sum(1 << i for i in range(j, bound, a)) for j in range(a)]
    fill = ((1 << bound) - 1) ^ positive
    stages = [*range(15), *([15, 16] * ((a - 39) // 2)), *range(17, 41)]

    @lru_cache(maxsize=8192)
    def word(board):
        # Temporarily fill the gaps. Height = highest row present + 1.
        return tuple((((board | fill) & col).bit_length() + a - 1) // a for col in cols)

    def classify(board):
        heights = word(board)
        k = min(heights)
        assert 1 <= k <= 10
        v = 1
        for height, j in zip(heights, stages, strict=True):
            v = tables[k - 1][j][v][height - k]
            if v == 0:
                break
        return v

    assert classify(start)
    assert word(start) == (12,) * (a - 13) + (13,) * 5 + (10,) + (11,) * 7
    for i in bits(positive & ((1 << first) - 1)):
        assert not classify(positive & ~(semigroup << i)), (a, i)
    pairs = []
    for i in bits(start):
        board = start & ~(semigroup << i)
        assert not classify(board)
        # Cross-check each height by locating the first missing playable label.
        for t, height in enumerate(word(board)):
            assert height == next(j // a for j in range(a + t, bound, a)
                                  if semigroup >> j & 1 and not board >> j & 1)
        reply = next(j for j in bits(board) if classify(board & ~(semigroup << j)))
        pairs.append((i, reply))

    rng = Random(a)
    positions = moves_checked = 0
    for _ in range(25):
        board = start
        for _ in range(16):
            if not board:
                break
            moves = list(bits(board))
            winning = [x for x in moves if classify(board & ~(semigroup << x))]
            assert classify(board) == int(not winning)
            positions += 1
            moves_checked += len(moves)
            board &= ~(semigroup << rng.choice(moves))
        if not board:
            assert classify(0)
    print(a, first, len(pairs), "answered,", positions, "positions,", moves_checked, "moves")
    return pairs


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    with gzip.open(HERE / "certificate.gz") as f:
        tables = [json.loads(line) for line in f]
    for a in (39, 41, 45, 57):
        pairs = test(a, tables)
        if a == 39:
            text = (HERE / "replies39.txt").read_text("ascii")
            assert text == "".join(f"{i} {reply}\n" for i, reply in pairs)
