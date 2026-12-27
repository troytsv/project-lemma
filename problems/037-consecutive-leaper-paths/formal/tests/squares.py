"""Check selected square witnesses on the literal board using diamond.py as input."""

from itertools import pairwise, product
from pathlib import Path
import sys


# Path visits, cycle visits, central links, default unordered open endpoints.
CASES = {
    3: (78, 76, 12, {(7, 9), (9, 2)}),
    4: (123, 120, 16, {(0, 3), (3, 0)}),
    5: (188, 186, 30, {(11, 15), (15, 4)}),
    6: (255, 252, 36, {(0, 5), (5, 0)}),
}


class VerificationError(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise VerificationError(reason)


def expect_failure(error_type, reason, check):
    try:
        check()
    except error_type as error:
        require(error.args == (reason,), f"wanted {reason!r}, got {error!r}")
    else:
        raise VerificationError(f"mutation passed, wanted {reason!r}")


def check_square(r, closed, walk, choices):
    path_count, cycle_count, link_count, endpoints = CASES[r]
    size = 3 * r + 1
    middle = range(r, 2 * r + 1)
    board = set(product(range(size), repeat=2))
    center = set(product(middle, repeat=2))
    sides = {p for p in board if (p[0] in middle) != (p[1] in middle)}
    corners = board - center - sides
    moves = {
        (sx * a, sy * b)
        for a, b in ((r, r + 1), (r + 1, r))
        for sx, sy in product((-1, 1), repeat=2)
    }

    def neighbours(point):
        x, y = point
        return {(x + dx, y + dy) for dx, dy in moves} & board

    def legal(source, target):
        return (target[0] - source[0], target[1] - source[1]) in moves

    visited = set(walk)
    require(visited <= board, "square outside the board")
    require(len(visited) == len(walk), "duplicate square")
    require(all(legal(a, b) for a, b in pairwise(walk)), "illegal consecutive move")
    if closed:
        require(legal(walk[-1], walk[0]), "illegal closing move")
    require(len(walk) == (cycle_count if closed else path_count), "wrong visit count")
    if not closed:
        require({walk[0], walk[-1]} == endpoints, "wrong open endpoints")

    missing_sides = {(2 * r, 3 * r)} if closed and r % 2 == 0 else set()
    require(center <= visited, "missing central square")
    require(sides - visited == missing_sides, "wrong omitted side squares")

    # Invert the two side projections from actual board coordinates.
    def diamond_site(point):
        x, y = point
        colour = (x + y) % 2
        if x in middle:
            exterior = y if y < r else y - 2 * r - 1
            return colour, (2 * (x - r), 2 * exterior + 1)
        exterior = x if x < r else x - 2 * r - 1
        return 1 - colour, (2 * exterior + 1, 2 * (y - r))

    diamond = {
        (wing, (x, y))
        for wing, x, y in product(range(2), range(2 * r + 1), range(2 * r + 1))
        if (x + y) % 2
    }
    wing_labels = {p: diamond_site(p) for p in visited & sides}
    omitted_labels = {diamond_site(p) for p in missing_sides}
    require(len(set(wing_labels.values())) == len(wing_labels), "aliased side projection")
    require(set(wing_labels.values()) == diamond - omitted_labels, "wrong diamond inventory")

    edges = list(pairwise(walk))
    if closed:
        edges.append((walk[-1], walk[0]))

    def diagonal(a, b):
        return all(abs(x - y) == 1 for x, y in zip(a, b))

    for a, b in edges:
        if a in sides and b in sides:
            wing_a, site_a = wing_labels[a]
            wing_b, site_b = wing_labels[b]
            require(wing_a == wing_b and diagonal(site_a, site_b), "bad projected wing edge")
        elif a in sides or b in sides:
            side, central = (a, b) if a in sides else (b, a)
            require(neighbours(side) & center == {central}, "bad side exit")
        else:
            require((a in center) != (b in center), "bad central or corner edge")

    # Recover the corner option for every link of the central path cover.
    options_used = {}
    all_options = set()
    for i, corner in enumerate(walk):
        if corner not in corners or (not closed and i in (0, len(walk) - 1)):
            continue
        a, b = walk[i - 1], walk[(i + 1) % len(walk)]
        require(neighbours(corner) == {a, b}, "corner has wrong physical neighbours")
        require(a in center and b in center and diagonal(a, b), "bad projected central link")
        options = frozenset(neighbours(a) & neighbours(b) & corners)
        require(len(options) == 2 and corner in options, "wrong physical corner choices")
        require(not all_options.intersection(options), "central links share an option")
        all_options.update(options)
        options_used[options] = corner

    declared = [frozenset(options) for options in choices]
    require(len(declared) == link_count, "wrong number of central links")
    require(len(options_used) == link_count, "wrong number of projected central links")
    require(set(declared) == options_used.keys(), "declared and physical corner choices differ")
    require(len(visited & corners) == link_count + (0 if closed else 2), "wrong corner count")
    return options_used


def check_pair(square, r, closed):
    walk, choices = square(r, closed)
    used = check_square(r, closed, walk, choices)
    check_square(r, closed, walk[::-1], choices)
    visited = set(walk)

    # Flip every option whose alternative is unused, keeping endpoint corners fixed.
    bits = 0
    alternate_cells = set(visited)
    changes = 0
    for i, options in enumerate(choices):
        initial = used[frozenset(options)]
        require(options[0] == initial, "default option disagrees with physical projection")
        alternate = options[1]
        if alternate not in visited:
            bits |= 1 << i
            alternate_cells.remove(initial)
            alternate_cells.add(alternate)
            changes += 1
    require(changes >= r * r, "too few independently flippable links")
    alternate_walk, alternate_choices = square(r, closed, bits=bits)
    check_square(r, closed, alternate_walk, alternate_choices)
    require(set(alternate_walk) == alternate_cells, "corner switch changed other visits")

    if closed:
        # The truncated cycle still has legal consecutive moves, but cannot close.
        expect_failure(
            VerificationError,
            "illegal closing move",
            lambda: check_square(r, True, walk[:-1], choices),
        )
        expect_failure(AssertionError, "ends", lambda: square(r, True, remove_exit=True))
    else:
        expect_failure(
            VerificationError,
            "duplicate square",
            lambda: check_square(r, False, walk[:1] + walk, choices),
        )


def main(original):
    source = Path(original).resolve(strict=True) / "diamond.py"
    require(source.is_file(), "missing original diamond.py")
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(source.parent))
    import diamond

    require(Path(diamond.__file__).resolve() == source, "loaded a different diamond.py")
    for r in CASES:
        for closed in (False, True):
            check_pair(diamond.square, r, closed)
    # At r=3 the wrong innermost matching closes the two outer chains separately.
    expect_failure(AssertionError, "disconnected", lambda: diamond.square(3, True, flip_inner=True))
    print("Square controls passed for r=3,4,5,6, including altered corner choices and defects.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: squares.py ORIGINAL")
    main(sys.argv[1])
