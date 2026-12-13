"""Print an optimal path in board order or traversal order. Python 3.10 or later."""
import argparse
from itertools import pairwise
from pathlib import Path


def build(h, n, mask=0):
    if h not in (7, 8) or n < 0:
        raise ValueError("use height 7 or 8 and nonnegative width")
    q = max(0, (n - (10 if h == 7 else 12)) // 6)
    if mask < 0 or mask.bit_length() > (6*q if h == 7 else 0):
        raise ValueError("mask must fit the inserted seven-row columns")
    if not n:
        return []
    seed = n - 6*q
    file = Path(__file__).with_name("seven.txt" if h == 7 else "eight.txt")
    width, cut, *words = file.read_text(encoding="ascii").splitlines()[seed-1].split()
    if int(width) != seed:
        raise ValueError("misordered coordinate table")
    b = int(cut)
    cells = [(ord(x[0])-65, int(x[1:])) for x in words]

    def shift(p):
        r, c = p
        return (r, c + 6*q if c >= b else c)

    path = [shift(cells[0])]
    for u, v in pairwise(cells):
        # Each crossing becomes 2q+1 jumps, alternating rows and advancing
        # three columns per jump. This applies all q insertions in one pass.
        if (u[1] < b) != (v[1] < b):
            step = 3 if u[1] < b else -3
            col = shift(u)[1]
            for j in range(1, 2*q+1):
                path.append((v[0] if j % 2 else u[0], col+j*step))
        path.append(shift(v))
    if mask:
        for i, (r, c) in enumerate(path):
            if r == 1 and b <= c < b+6*q and mask >> (c-b) & 1:
                path[i] = (5, c)
    return path


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("height", type=int, choices=[7, 8])
    cli.add_argument("width", type=int)
    cli.add_argument("--mask", type=lambda x: int(x, 0), default=0,
                     help="switch B to F in selected columns, low bit on the left")
    cli.add_argument("--list", action="store_true", help="print coordinates in visit order")
    args = cli.parse_args()
    try:
        path = build(args.height, args.width, args.mask)
    except ValueError as exc:
        cli.error(str(exc))
    if args.list:
        print(" ".join(chr(65+r)+str(c) for r,c in path))
        return
    index = {p: i for i, p in enumerate(path, 1)}
    print(f"{len(path)} visits, {args.height*args.width-len(path)} holes")
    field = len(str(len(path)))+1
    print(" " + "".join(str(j).rjust(field) for j in range(args.width)))
    for r in range(args.height):
        print(chr(65+r) + "".join(str(index.get((r,j), ".")).rjust(field) for j in range(args.width)))


if __name__ == "__main__":
    main()
