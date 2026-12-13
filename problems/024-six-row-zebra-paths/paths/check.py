"""Check witness geometry and compare the constructor with one-strip insertion."""

from collections import Counter
import json
from itertools import groupby, product
from pathlib import Path

from zebra import construct, load_witnesses, select_strips


SMALL_LENGTHS = (0, 1, 1, 2, 5, 26, 31, 36, 41, 48, 56, 62, 68, 74)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def length(width):
    if width < len(SMALL_LENGTHS):
        return SMALL_LENGTHS[width]
    return 6 * width - (4 if width % 4 == 2 else 3)


def path_edges(path):
    return zip(path, path[1:])


def physical(path, rows, columns):
    require(
        all(type(r) is int and type(c) is int and 0 <= r < rows and 0 <= c < columns
            for r, c in path),
        "out-of-bounds square",
    )
    require(len(set(path)) == len(path), "repeated square")
    for (r, c), (s, d) in path_edges(path):
        require((r - s)**2 + (c - d)**2 == 13, "illegal jump")


def offset(cell, extra):
    return cell[0], cell[1] + extra


def crossings(path, cut=10):
    return Counter(
        tuple(sorted((first, last), key=lambda cell: cell[1]))
        for first, last in path_edges(path)
        if min(first[1], last[1]) < cut <= max(first[1], last[1])
    )


def strip_paths(strips):
    used = Counter(cell for strip in strips for cell in strip)
    require(used == Counter(product(range(6), range(10, 22))), "strip partition")
    require(len(strips) == 9 and all(strips), "nine nonempty strips")
    result = {}
    for strip in strips:
        left = offset(strip[-1], -12)
        right = strip[0]
        bridge = [left, *strip, offset(right, 12)]
        physical([left, right], 6, 25)
        physical(bridge, 6, 25)
        require(crossings(bridge) == Counter({(left, right): 1}), "left cut renewal")
        require(crossings(bridge, 22) == Counter({
            (offset(left, 12), offset(right, 12)): 1,
        }), "right cut renewal")
        require((left, right) not in result, "duplicate crossing")
        result[left, right] = strip
    return result


def one_insertion(path, strips):
    """Expand one strip by indexing directions as ordered pairs."""
    require(crossings(path) == Counter(strips.keys()), "seed crossings")
    oriented = dict(strips)
    oriented.update({(right, left): cells[::-1] for (left, right), cells in strips.items()})
    translated = [offset(cell, 12) if cell[1] >= 10 else cell for cell in path]
    expanded = [translated[0]]
    for i, edge in enumerate(path_edges(path), start=1):
        expanded.extend(oriented.get(edge, ()))
        expanded.append(translated[i])
    return expanded


def midpoint(path, width):
    if width < 10 or width % 4 != 2:
        return

    def marked(cell):
        row, col = cell
        return row in (2, 3) or (row in (1, 4) and col % 4 in (2, 3))

    marks = {(r, c) for r, c in product(range(6), range(width)) if marked((r, c))}
    center = 3 * width - 2
    require(len(marks) == center and marks <= set(path), "marked squares")
    require(
        [i for i, (u, v) in enumerate(path_edges(path), start=1) if u in marks and v in marks]
        == [center],
        "marked midpoint",
    )
    rows = {path[center - 1][0], path[center][0]}
    require(len(rows & {2, 3}) == 1 and len(rows & {1, 4}) == 1, "midpoint rows")


def check_board(path, width):
    require(len(path) == length(width), "visit count")
    physical(path, 6, width)
    physical(path[::-1], 6, width)
    physical([(c, r) for r, c in path], width, 6)
    midpoint(path, width)
    midpoint(path[::-1], width)


def reject(call, reason):
    try:
        call()
    except ValueError as err:
        require(str(err) == reason, f"expected {reason!r}, got {err}")
    else:
        raise ValueError(f"expected rejection: {reason}")


def controls(seed, words, strips):
    reject(lambda: physical(seed[:-1] + [seed[-3]], 6, 20), "repeated square")
    reject(lambda: physical(seed + [(6, 0)], 6, 20), "out-of-bounds square")
    last_row, last_col = seed[-2]
    bad_end = next(
        (r, c) for r, c in product(range(6), range(20))
        if (r, c) not in seed and (r - last_row)**2 + (c - last_col)**2 != 13
    )
    reject(lambda: physical(seed[:-1] + [bad_end], 6, 20), "illegal jump")
    reject(lambda: check_board(seed[:-1], 20), "visit count")
    reject(lambda: strip_paths(words[:-1]), "strip partition")
    reject(lambda: strip_paths([words[0][::-1], *words[1:]]), "illegal jump")

    first_crossing = next(
        i for i, (u, v) in enumerate(path_edges(seed)) if (u[1] < 10) != (v[1] < 10)
    )
    prefix = seed[:first_crossing + 1]
    physical(prefix, 6, 20)
    reject(lambda: one_insertion(prefix, strips), "seed crossings")


def identity(paths):
    """Record the ordered path from each prescribed start, in start order."""
    return tuple(sorted(tuple(path) for path in paths))


def check_alternative(candidate, words):
    require(len(candidate) == 5 and all(candidate), "five nonempty paths")
    require(
        [(path[0], path[-1]) for path in candidate]
        == [(offset(path[0], -10), offset(path[-1], -10)) for path in words[:5]],
        "prescribed ends",
    )
    new_words = [[offset(cell, 10) for cell in path] for path in candidate] + words[5:]
    require(strip_paths(new_words).keys() == strip_paths(words).keys(), "prescribed crossings")
    return new_words


def new_identity(pattern, seen):
    fingerprint = identity(pattern)
    require(fingerprint not in seen, "duplicate alternative")
    seen.add(fingerprint)


def strip_readback(path, left_column, expected):
    """Recover the nine pieces lying inside one inserted slab."""
    starts = {piece[0] for piece in expected}
    result = []
    for inside, run in groupby(path, key=lambda cell: left_column <= cell[1] < left_column + 12):
        if inside:
            piece = [offset(cell, 10 - left_column) for cell in run]
            result.append(piece if piece[0] in starts else piece[::-1])
    require(identity(result) == identity(expected), "strip readback")


def check_selection(base, choices, patterns, seeds, words):
    width = base + 12 * len(choices)
    chosen = select_strips(choices, words)
    require(chosen == patterns, "choice mapping")
    path = construct(width, seeds, words, chosen)
    check_board(path, width)
    seed = seeds[base]
    surviving_seed = [cell if cell[1] < 10 else offset(cell, 12 * len(choices)) for cell in seed]
    right_column = 10 + 12 * len(choices)
    require(
        [cell for cell in path if cell[1] < 10 or cell[1] >= right_column] == surviving_seed,
        "seed path changed",
    )
    seed_holes = set(product(range(6), range(base))) - set(seed)
    holes = {cell if cell[1] < 10 else offset(cell, 12 * len(choices)) for cell in seed_holes}
    require(set(product(range(6), range(width))) - set(path) == holes, "seed holes changed")
    require(crossings(path) == crossings(seed), "renewed crossings")
    flipped = construct(width, {base: seed[::-1]}, words, chosen)
    require(flipped == path[::-1], "flipped traversal")
    for i, pattern in enumerate(patterns):
        strip_readback(path, 10 + 12 * i, pattern)
        strip_readback(flipped, 10 + 12 * i, pattern)
    return path


def check_alternatives(seeds, words):
    data_file = Path(__file__).with_name("alternatives.json")
    raw = json.loads(data_file.read_text(encoding="utf-8"))
    require(len(raw) == 136, "alternative count")
    candidates = [[list(map(tuple, path)) for path in item] for item in raw]
    patterns = {str(i): check_alternative(item, words) for i, item in enumerate(candidates, 1)}
    require(patterns["79"] == words, "base pattern identity")
    patterns["base"] = words

    seen = set()
    boards = set()
    for label in map(str, range(1, len(candidates) + 1)):
        pattern = patterns[label]
        new_identity(pattern, seen)
        path = check_selection(20, [label], [pattern], seeds, words)
        require(tuple(path) not in boards, "duplicate numbered path")
        boards.add(tuple(path))
    for base, choices in (
        (20, ["1", "136", "1"]),
        (22, ["136", "base", "7", "9"]),
        (31, ["13", "1", "87", "136", "base"]),
        (26, ["base", "base", "base"]),
    ):
        check_selection(base, choices, [patterns[label] for label in choices], seeds, words)

    first = candidates[0]
    damaged = first[0][:]
    damaged[1], damaged[2] = damaged[2], damaged[1]
    reject(lambda: check_alternative([damaged, *first[1:]], words), "illegal jump")
    reject(lambda: check_alternative([first[0][::-1], *first[1:]], words), "prescribed ends")
    reject(lambda: new_identity(patterns["1"][::-1], seen), "duplicate alternative")
    reject(lambda: construct(32, seeds, words, []), "width 32 needs exactly 1 strip choices")
    reject(lambda: select_strips(["137"], words), "strip choice must be 'base' or an integer from 1 to 136")


def main():
    raw = json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8"))
    seeds = {int(width): [tuple(cell) for cell in path] for width, path in raw["seeds"].items()}
    words = [[tuple(cell) for cell in strip] for strip in raw["strips"]]
    require(load_witnesses() == (seeds, words), "data readback")
    require(set(seeds) == set(range(1, 32)), "seed widths")
    strips = strip_paths(words)
    check_board(construct(0, seeds, words), 0)
    for width, seed in seeds.items():
        check_board(seed, width)
        require(construct(width, seeds, words) == seed, "seed readback")

    for base in range(20, 32):
        expected = seeds[base]
        for copies in range(1, 6):
            expected = one_insertion(expected, strips)
            width = base + 12 * copies
            actual = construct(width, seeds, words)
            require(actual == expected, f"insertion at width {width}")
            check_board(actual, width)
            require(crossings(actual) == crossings(seeds[base]), "renewed crossings")
    controls(seeds[20], words, strips)
    check_alternatives(seeds, words)
    print("Passed 31 seeds, width zero, nine strips, 60 expanded boards, and seven negative controls.")
    print("Passed all 136 alternatives at width 32, four mixed selections, and five new negative controls.")


if __name__ == "__main__":
    main()
