"""Check deliberate classifier faults and both exceptional column ranges."""
import reverse


def must_fail(f):
    try:
        f()
    except AssertionError:
        return
    raise RuntimeError("damaged classifier passed")


def regressions():
    edges = reverse.tables()
    reverse.opening(edges)
    # Change the edge out of 171 on the middle cycle to state 0.
    key = 10, 15, 12
    broken = edges.copy()
    broken[key] = edges[key][:171] + (1,) + edges[key][172:]
    must_fail(lambda: reverse.opening(broken))
    # Constant rejection loses the empty board. Constant acceptance
    # permits a move between two positions both labelled losing.
    for bit in (1, 2):
        broken = edges.copy()
        for height in range(1, 5):
            key = 1, 40, height
            broken[key] = (bit,) * len(edges[key])
        must_fail(lambda: reverse.verify(broken, 1))
    print("Three damaged classifiers rejected")


def displacement(a):
    # Build all relevant differences by addition of generators.
    semigroup = {0}
    for i in range(5 * a):
        if i in semigroup:
            semigroup.update(i + g for g in range(a, 2 * a - 5))
    short = wrap = 0
    for i in range(a):
        for j in range(a):
            z = next(t for t in range(4) if t * a + j - i in semigroup)
            if j == i:
                assert z == 0
            elif j < i:
                assert z == 2 + (i - j <= 5)
                short += z != 2 + (i - j < 5)
            else:
                assert z == 1 + (j - i >= a - 5)
                wrap += z != 1
            for t in range(5):
                assert (t >= z) == (t * a + j - i in semigroup)
    assert (short, wrap) == (a - 5, 15)
    print(a, 5 * a * a, "differences checked, errors with altered caps", short, wrap)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    regressions()
    for a in (15, 39, 41, 45, 57, 101):
        displacement(a)
