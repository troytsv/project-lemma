"""Numerical examples for Winning Openings in Interval Chomp.
Python 3.10+ and a C11 compiler. Run python examples.py in this directory.
Only examples are computed here. The uniform results are proved separately.
"""
from array import array
from functools import cache
from pathlib import Path
from subprocess import run
import argparse
import io
import os
import tempfile

if not __debug__:
    raise SystemExit("Run without -O. Assertions are part of the check.")


def elements(b):
    while b:
        t = b & -b
        yield t.bit_length()-1
        b ^= t


def sums(a, c, end):
    # Addition by literal generators, including the empty sum.
    values = {0}
    for x in range(end):
        if x in values:
            values.update(range(x+a, min(x+2*a-c+1, end)))
    return sum(1 << x for x in values)


def small():
    s = sums(3, 1, 20)
    whole = s ^ 1

    @cache
    def wins(board):
        return [x for x in elements(board) if not wins(board & ~(s << x))]

    assert [x for x in range(3, 9) if not wins(whole & ~(s << x))] == [3, 5]
    end = whole & ~(s << 4) & ~(s << 6)
    assert list(elements(end)) == [3, 5] and not wins(end)


def diagram(program, a, c, last):
    output = run([program, str(a), str(c), str(last), '150', '2'],
                 stdout=-1, timeout=210, check=True)
    f = io.BytesIO(output.stdout)
    wins = []
    while not (line := f.readline()).startswith(b'dag '):
        assert line
        if line.startswith(b'win '):
            wins.append(int(line.split()[1]))
    size, end = map(int, line.split()[1:])
    assert end == last
    nodes = array('I', [2*a, 0, 0]*2)
    for i in range(2, size):
        d, l, h = map(int, f.readline().split())
        assert 0 <= l < i and 0 <= h < i and l != h
        assert 0 < d < min(nodes[3*l], nodes[3*h])
        nodes.extend((d, l, h))
    roots = [0]*a + list(map(int, f.readline().split()))
    assert len(roots) == end+1 and max(roots) < size
    assert f.readline().startswith(b'end ') and not f.read()
    return roots, nodes, wins


def play(program, a, last, expected, c=10):
    roots, nodes, printed = diagram(program, a, c, last)
    end = last+4*a+1
    s = sums(a, c, end)
    start = s ^ 1
    assert all(s >> z & 1 for z in range(2*a, end))
    assert all(not (s >> d & 1) for d in nodes[6::3])
    cuts = [~(s << z) for z in range(end)]

    def move(board, x):
        assert board >> x & 1
        return board & cuts[x]

    def lost(board):
        missing = start ^ board
        r = (missing & -missing).bit_length()-1
        assert a <= r <= last and board.bit_length() <= r+2*a
        t = roots[r]
        while t >= 2:
            d = nodes[3*t]
            t = nodes[3*t+1+((board >> (r+d)) & 1)]
        return t

    def replies(board):
        return [z for z in elements(board) if lost(move(board, z))]

    seen = []
    for x in elements(start & ((1 << (last+1))-1)):
        b = move(start, x)
        assert b.bit_count() == x-1
        if lost(b):
            seen.append(x)
    assert seen == printed == expected

    if seen:
        # For x >= first+2a, x+S is contained in first+S.
        first = seen[0]
        assert first+2*a-1 == last
        for x in range(last+1, last+2*a+1):
            assert move(move(start, x), first) == move(start, first)
    else:
        # No earlier move wins even with arbitrary later deletions.
        assert a == 36 and last == 449 and c == 10
        for x in elements(start & ((1 << last)-1)):
            t = roots[x]
            while t >= 2 and x+nodes[3*t] < last:
                t = nodes[3*t+2]
            assert not t
        # The ray from 449 is paired consecutively from that origin.
        assert all((s >> (z-1) & 5) == 5 for z in elements(s)
                   if z % 2 and z+1 < end)

    print((a, c), seen, 'through', last, flush=True)
    if (a, c) == (29, 10):
        assert [z for z in replies(move(start, 393)) if 364 <= z <= 366] == [365]
    if a == 38:
        assert replies(move(start, 545)) == [478]
        assert replies(move(start, 455)) == [382, 384, 386]
        assert replies(move(start, 561)) == [486, 488, 490]
        assert all(529 in replies(move(start, x)) for x in range(567, 596))
    if a != 37:
        return

    after = move(start, 533)
    assert sum(z < 533 for z in elements(after)) == 487
    assert [z for z in elements(after) if z >= 533] == [*range(534, 570), *range(598, 607)]
    assert replies(move(start, 534)) == [504, 531]
    assert replies(move(start, 551)) == [486]
    paths = options = 0
    for x in seen:
        p = move(start, x)
        for y in elements(p):
            q = move(p, y)
            answers = replies(q)
            assert not lost(q) and answers
            paths += 1
            options += len(answers)
            if x != 533:
                continue
            if y in (103, 104):
                assert answers == [38]
            if y == 606:
                assert answers == [605]
            for u, v in ((532, 496), (569, 504), (531, 604), (604, 531),
                         (540, 567), (568, 542)):
                if y == u:
                    assert v in answers
    clash = move(move(after, 103), 38)
    assert clash >> 104 & 1 and not clash >> 38 & 1
    assert (paths, options) == (2140, 14922)
    print(paths, 'attacks,', options, 'winning answers', flush=True)


def menus():
    # Independent minimum by dynamic programming on the set of games hit.
    for a, expected in [(77, 4), (78, 8)]:
        unions = {}
        for c in range(1, 21):
            if c % 2:
                w = range(a, 2*a-c+1, 2) if a % 2 else []
            elif c in (2, 4):
                w = []
            elif c == 6:
                w = [11*a-8 if a % 2 else 16*a-26]
            elif a % 2:
                w = range(15*a-2*c-2, 15*a-c-5, 2) if c >= 10 else []
            else:
                w = [15*a-4*c-1, 16*a-4*c-2]
            for x in w:
                unions[x] = unions.get(x, 0) | (1 << c)
        best = {0: 0}
        for mask in set(unions.values()):
            for hit, n in list(best.items()):
                new = hit | mask
                best[new] = min(n+1, best.get(new, 100))
        assert best[max(best)] == expected
        if a == 77:
            assert (unions[77] | unions[839] | unions[1133] | unions[1117]) == max(best)
        print('minimum list size at', a, expected)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args.add_argument('--lean-clang', action='store_true',
                      help='use --cc with the Windows Lean distribution clang')
    options = args.parse_args()
    home = Path(__file__).resolve().parent
    source = home/'engine.c'
    if not source.exists():
        source = home.parent/'engine.c'
    flags = ['-DCHOMP_NO_HEADERS', '-fno-builtin', '-fuse-ld=lld',
             '--rtlib=compiler-rt'] if options.lean_clang else []
    small()
    menus()
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder)/('check.exe' if os.name == 'nt' else 'check')
        run([options.cc, '-std=c11', '-O3', *flags, source, '-o', exe], check=True)
        play(exe, 36, 449, [])
        play(exe, 37, 606, [533, 535, 537, 539])
        play(exe, 38, 604, [529, 566])
        play(exe, 29, 395, [338, 340, 342])
        play(exe, 31, 504, [443, 445, 447, 449])


if __name__ == '__main__':
    main()
