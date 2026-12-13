"""Construct zebra paths on boards with one side of length six."""

import argparse
import json
from pathlib import Path


def shift(cell, columns):
    row, col = cell
    return row, col + columns


def load_witnesses():
    data_file = Path(__file__).with_name("witnesses.json")
    data = json.loads(data_file.read_text(encoding="utf-8"))
    seeds = {int(width): list(map(tuple, path)) for width, path in data["seeds"].items()}
    strips = [list(map(tuple, path)) for path in data["strips"]]
    return seeds, strips


def load_alternatives():
    data_file = Path(__file__).with_name("alternatives.json")
    return json.loads(data_file.read_text(encoding="utf-8"))


def select_strips(choices, strips):
    """Decode the one-based alternatives in left-to-right order."""
    alternatives = load_alternatives()
    sequence = []
    for choice in choices:
        if choice == "base":
            sequence.append(strips)
            continue
        try:
            number = int(choice)
        except ValueError:
            number = 0
        if not 1 <= number <= len(alternatives):
            raise ValueError(f"strip choice must be 'base' or an integer from 1 to {len(alternatives)}")
        paths = [[shift(cell, 10) for cell in path] for path in alternatives[number - 1]]
        sequence.append(paths + strips[5:])
    return sequence


def construct(width, seeds, strips, strip_sequence=None):
    """Return a longest path as (row, column) pairs, both zero-based."""
    if width < 0:
        raise ValueError("width must be nonnegative")
    copies = max(0, (width - 20) // 12)
    if strip_sequence is None:
        strip_sequence = [strips] * copies
    if len(strip_sequence) != copies:
        raise ValueError(f"width {width} needs exactly {copies} strip choices")
    if width == 0:
        return []
    if width < 20:
        return seeds[width][:]

    seed = seeds[20 + (width - 20) % 12]
    if copies == 0:
        return seed[:]

    # For each crossing, the strip starts at the old right endpoint
    # and ends at the old left endpoint translated twelve columns.
    by_copy = [
        {(shift(strip[-1], -12), strip[0]): strip for strip in pattern}
        for pattern in strip_sequence
    ]
    translation = 12 * copies
    result = [shift(seed[0], translation) if seed[0][1] >= 10 else seed[0]]
    for start, end in zip(seed, seed[1:]):
        starts_left = start[1] < 10
        ends_left = end[1] < 10
        if starts_left != ends_left:
            crossing = (start, end) if starts_left else (end, start)
            block = [
                shift(cell, 12 * copy)
                for copy, by_crossing in enumerate(by_copy)
                for cell in by_crossing[crossing]
            ]
            result.extend(block if starts_left else reversed(block))
        result.append(end if ends_left else shift(end, translation))
    return result


def numbered_grid(path, rows, columns):
    visits = {cell: i for i, cell in enumerate(path, start=1)}
    field = len(str(len(path)))
    return "\n".join(
        " ".join(str(visits.get((row, col), ".")).rjust(field) for col in range(columns))
        for row in range(rows)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, help="the other side length")
    parser.add_argument("--transpose", action="store_true", help="display width x 6")
    parser.add_argument("--visits", type=int, help="show a prefix of this length")
    parser.add_argument(
        "--choices", nargs="+", metavar="CHOICE",
        help="one choice per inserted strip, left to right (base or 1 through 136)",
    )
    args = parser.parse_args()
    if args.width < 0:
        parser.error("width must be nonnegative")

    seeds, strips = load_witnesses()
    try:
        sequence = select_strips(args.choices, strips) if args.choices is not None else None
        path = construct(args.width, seeds, strips, sequence)
    except ValueError as error:
        parser.error(str(error))
    if args.visits is not None:
        if not 0 <= args.visits <= len(path):
            parser.error(f"visits must be between 0 and {len(path)}")
        path = path[:args.visits]
    rows, columns = 6, args.width
    if args.transpose:
        rows, columns = columns, rows
        path = [(col, row) for row, col in path]
    print(f"{rows} x {columns}, {len(path)} visits")
    if rows and columns:
        print(numbered_grid(path, rows, columns))


if __name__ == "__main__":
    main()
