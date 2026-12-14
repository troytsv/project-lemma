"""Use integer sets and ordinary addition to check the responses after 421."""
from functools import cache
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def probe(a, tables):
    x = 11 * a - 8
    # Everything from x+2a is deleted. Include one extra deleted row
    # to find the first missing playable member of every residue class.
    limit = x + 3 * a
    semigroup = {0}
    for n in range(1, limit):
        if any(n - i in semigroup for i in range(a, 2 * a - 5)):
            semigroup.add(n)
    assert semigroup == {0} | set(range(a, 2 * a - 5)) | set(range(2 * a, limit))
    columns = [sorted(z for z in semigroup if z and z % a == i) for i in range(a)]
    stages = [*range(15), *([15, 16] * ((a - 39) // 2)), *range(17, 41)]

    @cache
    def cone(t):
        return {t + n for n in semigroup if t + n < limit}

    def play(board, t):
        assert t in board
        return board - cone(t)

    def heights(board):
        return [next(z // a for z in col if z not in board) for col in columns]

    def label(board):
        word = heights(board)
        k = min(word)
        state = 1
        for j, h in zip(stages, word, strict=True):
            key = (k, j, state, h - k)
            state = tables[k - 1][j][state][h - k]
        return state, key

    def answers(board):
        return {y: key for y in sorted(board)
                for bit, key in [label(play(board, y))] if bit == 1}

    opened = play(semigroup - {0}, x)
    assert label(opened)[0] == 1 and len(opened) == x - 1
    assert label(play(semigroup - {0}, x - 1))[0] == 0
    pairs = []
    count = 0
    for t in sorted(opened):
        board = play(opened, t)
        assert label(board)[0] == 0
        if a == 39:
            wins = answers(board)
            count += len(board)
            assert wins, t
            pairs.append((t, min(wins)))
        else:
            assert any(label(play(board, y))[0] for y in sorted(board)), t
    print(a, x, len(opened), "positive replies, all answered")
    if a != 39:
        return

    rows = (HERE / "replies39.txt").read_text("ascii").splitlines()
    assert rows == [f"{t} {y}" for t, y in pairs]
    print(count, "legal third moves checked, all 420 least answers matched")
    assert heights(opened) == [12] * 26 + [13] * 5 + [10] + [11] * 7
    assert 498 in opened and 493 not in opened and (498, 497) in pairs

    # The five-column exception leaves 157 alive because 157 - 84 = 73.
    # Dropping the right wrap after 80 would remove three extra points.
    for t, y, extra in [(84, 157, {157}), (80, 117, {153, 154, 155})]:
        board = play(opened, t)
        assert extra <= board and all(z - t not in semigroup for z in extra)
        assert label(play(board, y))[0] == 1
        changed = board - extra
        assert label(changed)[0] == 1 and not answers(changed)
        print(x, t, "answer", y, "label flips on extra deletion", sorted(extra))

    # One changed terminal edge kills every winning answer after 389.
    board = play(opened, 389)
    wins = answers(board)
    assert len(board) == 382 and sorted(wins) == [*range(356, 381, 2), 383]
    assert set(wins.values()) == {(9, 40, 1, 0)}
    print("After 421 389:", len(board), "legal,", len(wins), "winning", sorted(wins))
    row = tables[8][40][1]
    assert row[0] == 1
    row[0] = 0
    try:
        assert label(opened)[0] == 1 and label(board)[0] == 0
        assert not answers(board)
    finally:
        row[0] = 1
    print("Changed terminal edge leaves no accepted answer")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    with gzip.open(HERE / "certificate.gz") as f:
        tables = [json.loads(line) for line in f]
    for a in (39, 41, 43):
        probe(a, tables)
