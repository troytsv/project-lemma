"""Check the nine walks on the original boards. Run with python3 check.py [paths.txt].

Each ASCII line is r n P y x word or r n C y x word. The zero-based start
(row y, column x) is visit 1. Each digit 4a+2b+c gives a jump of magnitudes
(r+a, r+1-a), negating the row step for b and the column step for c.
The closing jump of a cycle is implicit.
"""

import sys
from pathlib import Path


REQUIRED = {(r, 3*r + 3, "P") for r in (3, 4, 5, 6, 8, 10)}
REQUIRED.update({(3, 13, "P"), (3, 13, "C"), (4, 19, "P")})


def require(ok, message):
    if not ok:
        raise ValueError(message)


def decode(line):
    r, n, kind, y, x, word = line.split()
    require(all(v.isdecimal() for v in (r, n, y, x)), "expected unsigned decimals")
    r, n, y, x = map(int, (r, n, y, x))
    key = r, n, kind
    require(key in REQUIRED, f"unexpected board or walk {key}")
    squares = [(y, x)]
    for digit in word:
        require(digit in "01234567", "invalid direction digit")
        d = int(digit)
        dy, dx = r + (d >> 2), r + 1 - (d >> 2)
        y += -dy if d & 2 else dy
        x += -dx if d & 1 else dx
        squares.append((y, x))
    return key, squares


def check(key, squares, reverse=False):
    r, n, kind = key
    m = (r + 1) * n
    require(len(squares) == 2*m - (2 if kind == "C" else 0), "wrong visit count")
    require(all(0 <= y <= 3*r and 0 <= x < n for y, x in squares), "off board")

    def legal(u, v):
        return sorted((abs(u[0] - v[0]), abs(u[1] - v[1]))) == [r, r + 1]

    require(all(legal(u, v) for u, v in zip(squares, squares[1:])), "illegal jump")
    require(len(set(squares)) == len(squares), "repeated square")
    middle = [r <= y <= 2*r for y, x in squares]
    if kind == "C":
        require(legal(squares[-1], squares[0]), "missing closing jump")
        require(sum(middle) == m, "cycle missing middle square")
        require(sum(x and y for x,y in zip(middle,middle[1:]+middle[:1])) == 2,
                "expected two direct jumps on cycle")
        return

    require(sum(middle) == m, "missing middle square")
    # j is the visit just before a direct middle-to-middle jump.
    jumps = [j for j in range(1, len(middle)) if middle[j-1] and middle[j]]
    require(len(jumps) == 1, "expected one direct middle jump")
    j = jumps[0]
    y, x = squares[j-1]
    expected = m - m % 2 if (y - r + x) % 2 else m + m % 2
    require(j == expected, "wrong split")
    if n == 3*r + 3:
        outer = [v for u, v in squares[j-1:j+1] if v <= r or v >= 2*r + 2]
        require(len(outer) == 1 and (r % 2 or outer[0] % 2), "wrong outer end")
    if key == (4, 19, "P"):
        target = (94, (8, 5), (4, 0)) if reverse else (96, (4, 0), (8, 5))
        require((j, squares[j-1], squares[j]) == target, "wrong prescribed jump")
    return j


def reject(key, squares, reason):
    try:
        check(key, squares)
    except ValueError as exc:
        if str(exc) == reason:
            return
        raise
    raise ValueError(f"accepted invalid walk with {reason}")


def boundary(walks):
    # Follow the visit numbers of the 96-visit path, inserting two new squares.
    p = walks[3, 12, "P"]
    q = p[7:31][::-1] + [(1, 1), p[1]] + p[3:7][::-1] + [(0, 0)] + p[31:]
    require(q[0] == (7, 7), "wrong boundary start")
    for w in (q, q[::-1]):
        check((3, 12, "P"), w)

    # Draw the family-zero square by its physical coordinates on the 10 by 12 board.
    marks = {(3+k, i+7*((k+i)%2)):(2*k, 2*i-1) for k in range(4) for i in range(1,4)}
    sites = {(l+7*((l+3+j)%2), 3+j):(2*l+1, 2*j-2) for l in range(3) for j in range(1,5)}
    diagram = {**marks, **sites}
    require(sites[7, 7] == (1, 6), "wrong corner site")
    inside = {x for x, (y,z) in diagram.items() if 2 <= y <= 4 and 2 <= z <= 4}
    for w, holes in ((p,3), (q,4)):
        pairs = [(x,y) for x,y in zip(w,w[1:]) if x in diagram and y in diagram]
        require(2*len(sites)-len(pairs) == holes, "wrong site deficit")
        crossings = {(x,y) if y in inside else (y,x) for x,y in pairs if (x in inside) != (y in inside)}
        # Order each pair from the outer ring to the inner square, regardless of traversal.
        require(crossings == {((4,1),(1,5)), ((7,5),(4,9))}, "wrong two entries")
    print("10 by 12 boundary path also passed at 96, site deficits 3 and 4 with the same two entries")


def collision():
    # All common exterior neighbours in layer 1 of the actual four marks.
    for a, bad in ((0,(8,6)), (1,(1,6))):
        def common(j, high):
            pair = [(4+((1+a+i+high)%2), i+7*high) for i in (j-1,j)]
            return {(y,x) for y in (1,8) for x in range(13)
                    if all({abs(y-v),abs(x-u)} == {3,4} for v,u in pair)}
        require(common(3,0) == common(3,1) == {bad}, "central crossing not forced to repeat")
        choices = [common(j,h) for j in (1,5) for h in (0,1)]
        # There can be two options for a single pair. Choose different squares simultaneously.
        require([{x for y,x in c} for c in choices] == [{4},{4,11},{1,8},{8}],
                "wrong available columns for outer exchanges")
        picked = [next(v for v in c if v[1] == x) for c,x in zip(choices,(4,11,1,8))]
        require(len(set(picked)) == 4, "outer exchanges do not work")
    print("10 by 13 interfaces 1 and 5 work, interface 3 repeats one square in each family")


def turns(walk):
    # Restore the cut edge and trace the contracted cycle in Figure 2.
    family = walk[:52]
    require({abs(u-v) for u,v in zip(family[-1],family[0])} == {3,4}, "wrong first cut")
    order = [2, 0, 1, 4, 5, 3]
    top = [(4,x) for x in (9,7,1,11,5,3)]
    bottom = [(5,x) for x in (2,0,8,4,12,10)]
    for j, i in enumerate(order):
        require((top[j][1],bottom[j][1]) == (i+7*((i+1)%2), i+7*(i%2)), "wrong index")
    labels = [5,11,4,8,1,6]
    other = [0,2,1,4,3,5]
    expected = {frozenset((top[i],bottom[other[i]])):labels[i] for i in range(6)}
    for row in (top,bottom):
        for start in (0,2,4):
            expected[frozenset(row[start:start+2])] = None
    where = [i for i,v in enumerate(family) if v in top or v in bottom]
    require(len(where) == 12, "missing turn")
    for i,j in zip(where,where[1:]+[where[0]+len(family)]):
        arc = (family + family)[i:j+1]
        ends = frozenset((arc[0],arc[-1]))
        require(ends in expected, "wrong turn endpoints")
        label = expected.pop(ends)
        if label is not None:
            require(len(arc) == 3 and arc[1][1] == label, "wrong displayed link")
    require(not expected, "missing displayed link or turn")
    print("10 by 13 family zero, six turns and six labelled links checked")


def main(source):
    walks = {}
    for number, line in enumerate(source.read_text(encoding="ascii").splitlines(), 1):
        try:
            key, squares = decode(line)
            require(key not in walks, f"duplicate walk {key}")
            j = check(key, squares)
            back = check(key, squares[::-1], reverse=True)
        except ValueError as exc:
            raise ValueError(f"line {number}: {exc}") from exc
        walks[key] = squares
        detail = f"middle jump after {j} visits forward and {back} in reverse" if j else "closed"
        print(*key, len(squares), "visits,", detail)
    require(set(walks) == REQUIRED, f"missing walks {sorted(REQUIRED - walks.keys())}")
    boundary(walks)
    collision()

    path = walks[3, 13, "P"]
    turns(path)
    reordered = [path[51]] + path[:50] + path[54:] + [path[52]]
    require(walks[3, 13, "C"] == reordered, "wrong cycle cut in the worked example")
    require(path[3:6] == [(4,7),(1,11),(5,8)] and path[35:38] == [(4,1),(8,4),(5,0)],
            "wrong labels on the illustrated exchange")
    narrow = walks[4, 15, "P"]
    require(narrow[8:10] == [(9,0),(5,5)], "example of a legal ordinary jump from column zero")
    j = check((4,15,"P"),narrow)
    require(j == 76 and narrow[j-1:j+1] == [(4,8),(8,13)], "wrong 13 by 15 direct jump")
    print("13 by 15 ordinary jump from column zero, direct jump", narrow[j-1], narrow[j])
    # Undo the last step of the prefix. Every jump remains legal and on board.
    reject((3, 13, "P"), path[:-1] + [path[-3]], "repeated square")
    # This prefix has the right cycle length but both ends are exterior.
    reject((3, 13, "C"), path[:-2], "missing closing jump")
    reject((4, 19, "P"), walks[4, 19, "P"][::-1], "wrong prescribed jump")
    print("PASS: nine walks in both directions and three rejected controls")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("usage: python3 check.py [paths.txt]")
    try:
        main(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("paths.txt"))
    except (OSError, ValueError) as error:
        sys.exit(f"FAIL: {error}")
