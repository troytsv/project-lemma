"""Small binary rotations, with position i stored in bit i. No Lean inputs."""
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def turn(word, s, n):
    """Send the bit at i to i+s."""
    s %= n
    return ((word << s) | (word >> (n - s))) & ((1 << n) - 1)


def reads_zero(x, rows):
    return all((x & row).bit_count() % 2 == 0 for row in rows)


def hits(x, rows, n):
    # There is one shift for the whole word. Recover u_i = x_(i+s).
    return {s for s in range(n) if reads_zero(turn(x, -s, n), rows)}


def differences(row, n):
    levels = []
    while row:
        require(len(levels) < n // 3, "difference should vanish")
        levels.append(row)
        row ^= turn(row, 3, n)
    return levels


def witness(M):
    n, m = 3 * M, min(M, 3)
    levels = differences(1 | (1 << M), n)
    require(len(levels) == M, "wrong chord height")
    return tuple(turn(row, j * M, n) for j, row in enumerate(levels[-m:]))


def heads(rows, n):
    span = {0}
    for row in rows:
        require(0 < row < 1 << n and row not in span, "dependent or invalid check")
        span = span | {row ^ u for u in span}
    pairs = set()
    for row in span - {0}:
        levels = differences(row, n)
        zero = {s for s in range(n) if not (levels[-1] & (1 << (-s % n)))}
        phases = {s % 3 for s in zero}
        require(len(phases) == 1 and len(zero) == n // 3, "missing unique zero phase")
        pairs.add((len(levels) - 1, phases.pop()))
    return pairs


def check_word_space(n, rows):
    require(witness(n // 3) == rows, "offsets do not give the stated masks")
    pairs = heads(rows, n)
    require({r for r, _ in pairs} == set(range(len(rows))) and
            len({i for _, i in pairs}) == len(pairs) == len(rows), "head collision")
    # Test the literal union of shifted subspaces in the forward direction.
    kernel = {x for x in range(1 << n) if reads_zero(x, rows)}
    require(len(kernel) == 1 << (n - len(rows)), "kernel dimension")
    image = {turn(u, s, n) for u in kernel for s in range(n)}
    require(image == set(range(1 << n)), "a word was missed")
    print(f"n={n}: {len(kernel)} kernel words, {len(image)} words covered")


def wrong_offset(n, good, bad, x, s):
    require(s in hits(x, good, n), "positive word failed")
    pairs = heads(bad, n)
    require(len(bad) == len(good) and
            len({i for _, i in pairs}) < len({r for r, _ in pairs}), "expected repeated phase")
    require(not hits(x, bad, n), "incorrect offsets still cover the test word")
    print(f"n={n}: changed offsets preserve rank and miss word {x}")


def quantifiers(n, rows):
    # The constant words can supply either bit separately, but
    # their rotations cannot produce a nonconstant word. No one shift of
    # the covering kernel works for every word: give it a rotated nonmember.
    constants = {0, (1 << n) - 1}
    for i in range(n):
        require({(u >> i) & 1 for u in constants} == {0, 1}, "individual coordinates")
    require(all(turn(u, j, n) != 1 for j in range(n) for u in constants), "constant rotation")
    for j in range(n):
        require(j not in hits(turn(1, j, n), rows, n), "uniform shift")


def main():
    rows = {3: (3,), 6: (5, 54), 12: (153, 1300, 2925)}
    for n, masks in rows.items():
        check_word_space(n, masks)
    wrong_offset(6, rows[6], (5, 45), 3, 2)
    wrong_offset(12, rows[12], (153, 1300, 1755), 67, 6)
    for n in (3, 12):
        quantifiers(n, rows[n])
    print("n=3 and 12: separate coordinates and a uniform shift both change the condition")

    # At 48 inspect the checks and a small family of words, not the whole space.
    rows48 = witness(16)
    require(len(rows48) == 3 and len({i for _, i in heads(rows48, 48)}) == 3, "length 48")
    sample = [0, (1 << 48) - 1, 0x123456789abc, *(1 << i for i in range(48))]
    require(all(hits(x, rows48, 48) for x in sample), "length 48 sample")
    print("n=48: three independent checks, distinct phases, 51 sample words covered")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        sys.exit("usage: python3 -I -B verification/examples.py")
    main()
