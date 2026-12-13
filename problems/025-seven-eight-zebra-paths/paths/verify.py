"""Standalone check of the finite evidence on eight rows. Python 3.10+, no packages."""
from collections import Counter
from itertools import pairwise, product
from pathlib import Path
import re
import time

def require(condition, msg):
    if not condition:
        raise ValueError(msg)

def length(n):
    if n < 9:
        return (0, 1, 1, 3, 12, 34, 41, 48, 55)[n]
    return 8*n - (7, 7, 8, 9, 8, 7)[n % 6]

def cell(token):
    require(re.fullmatch('[A-H](0|[1-9][0-9]*)', token), token)
    return ord(token[0])-65, int(token[1:])

def seeds():
    result = {}
    for line in Path(__file__).with_name('eight.txt').read_text(encoding='ascii').splitlines():
        n, b, *p = line.split()
        n, b = int(n), int(b)
        require(n not in result and (b == 0 if n < 12 else 3 <= b <= n-3), 'cut')
        result[n] = b, list(map(cell, p))
    require(sorted(result) == list(range(1, 18)), 'missing seed')
    return result

def graph(n):
    # Edge construction separate from the squared-distance test for paths.
    V = set(product(range(8), range(n)))
    return {(r,c): V & {(r+i,c+j) for i in (-3,-2,2,3)
                         for j in (5-abs(i),abs(i)-5)} for r,c in V}

def parts(G, deleted):
    left = G.keys() - deleted
    while left:
        todo = [left.pop()]
        for x in todo:
            fresh = left & G[x]
            left -= fresh
            todo.extend(fresh)
        yield set(todo)

def cover(n):
    inner, outer = (({2,3,4,5},{3,4}) if n % 6 == 2 else ({0,3,4,5},{4,5}))
    return {(r,c) for r,c in product(range(8),range(n)) if r in (3,4)
            or r in (2,5) and c%6 in inner or r in (0,7) and c%6 in outer}

def check_cover(G, T, size):
    require(len(T) == size and sum((r+c)%2 for r,c in T)*2 == size, 'unbalanced')
    require(all(G[v] <= T for v in G.keys()-T), 'uncovered edge')

def check_upper(n):
    G = graph(n)
    if n <= 4:
        c = list(parts(G, set()))
        if n == 4:
            require(len(c) == 2 and all(len(p)==16 and sum(len(G[v])==1 for v in p)==6
                    and len({(r%2) ^ (j in (1,2)) for r,j in p})==1 for p in c), 'four')
        else:
            require(max(map(len,c), default=0)==length(n), 'tiny')
        return
    if n == 7:
        check_cover(G, {v for v in G if v[1] in (2,3,4)}, 24)
        return
    if n%6 in (2,4):
        T = cover(n)
        check_cover(G, T, 4*n-4)
        if n == 8:
            U = {(c,r) for r,c in T}
            check_cover(G, U, 28)
            require((3,1) in T-U, 'same cover')
        return
    S = {(r,j) for r,j in G if r in (3,4)}
    if n == 5:
        chains = ('A0 C3 F1 H4','A4 C1 F3 H0','A1 C4 F2 C0 A3','H1 F4 C2 F0 H3')
        expected = {1:12,4:2,5:2}
        nontrivial = {frozenset(c) for c in parts(G,S) if len(c)>1}
        require(nontrivial=={frozenset(map(cell,x.split())) for x in chains}, 'chains')
        for line in chains:
            p = list(map(cell,line.split()))
            for i,v in enumerate(p):
                require(G[v]-S == set(p[max(0,i-1):i+2])-{v}, 'chain edge')
        interior = {cell(x) for line in chains for x in line.split()[1:-1]}
        for rule in ('H0 E2','H4 E2','B0 D3 E2','B4 D1 E2','A1 D3','A3 D1',
                     'D3 A1 G1 B0','D1 A3 G3 B4','G1 D3 E4','G3 D1 E0',
                     'E4 G1 B2 H2','E0 G3 B2 H2','B2 E0 E4','H2 E0 E4'):
            v,*opts = map(cell,rule.split())
            require(G[v]-interior == set(opts), rule)
    elif n == 6:
        S |= set(product((2,5),(2,3)))
        expected = {1:16,2:8}
    elif n % 6 == 3:
        k = (n-3)//6
        S |= {(r,j) for r in (2,5) for j in range(3,n-3) if j%6 not in (0,2)}
        expected = {1:30,3:2,6:2} if n==9 else {1:4*n-4*k-4,2:4,4*k+2:2}
    else:
        S |= set(product((2,5),range(2,n-2)))
        expected = {1:4*n-8,2:8}
    sizes = Counter(map(len, parts(G,S)))
    require(sizes==expected, (n, sizes, expected))
    require(8*n - (sum(sizes.values())-len(S)-1) - (n==5)==length(n), 'upper')

def check(n, path, b):
    require(len(path)==length(n), 'length')
    require(len(path)==len(set(path)), 'repeated square')
    require(all(0<=r<8 and 0<=j<n for r,j in path), 'off board')
    require(all((r-s)**2+(i-j)**2==13 for (r,i),(s,j) in pairwise(path)), 'jump')
    if n >= 10 and n%6 in (2,4):
        T = cover(n)
        t = len(T)
        require([v in T for v in path]==[False,True]*(t//2)+[True,False]*(t//2), 'switch')
    if b:
        actual = {frozenset((v,w)) for v,w in pairwise(path) if (v[1]<b)!=(w[1]<b)}
        wanted = {frozenset(((r,j),(s,j+3))) for r,s in enumerate((2,3,0,1,6,7,4,5))
                  for j in range(b-3,b)}
        require(wanted == actual, 'crossing edges')

def insert(path,b):
    # Use the destination and source coordinates in traversal order, in both senses.
    def shift(v):
        r,c = v
        return r, c+6 if c>=b else c
    out = [shift(path[0])]
    for v,w in pairwise(path):
        if (v[1]<b)!=(w[1]<b):
            out.extend([(w[0],w[1]+(6 if w[1]<b else 0)),(v[0],v[1]+(6 if v[1]<b else 0))])
        out.append(shift(w))
    return out

def main():
    start = time.process_time()
    data = seeds()
    visits = jumps = extensions = 0
    check_upper(0)
    check(0,[],0)
    for n,(b,p) in data.items():
        print(f'{n:2}   {len(p):3} visits    cut {b or "-"}')
        for i in range(21 if b else 1):
            width = n+6*i
            check_upper(width)
            check(width,p,b)
            check(width,p[::-1],b)
            visits += len(p)
            jumps += len(p)-1
            if b and i<20:
                p = insert(p,b)
                extensions += 1
    b,p = data[12]
    for q,z,reason in [(p[:-1],b,'length'),(p[:-1]+p[:1],b,'repeated square'),
                       (p[:-1]+[(8,1)],b,'off board'),(p[1:2]+p[:1]+p[2:],b,'jump'),
                       (p,b+1,'crossing edges')]:
        try:
            check(12,q,z)
        except ValueError as err:
            if str(err)!=reason:
                raise
        else:
            raise RuntimeError('negative control passed: '+reason)
    print('PASS: 17 seeds, widths 0..137,',extensions,'insertions,',visits,'visits,',
          jumps,'jumps in each direction, 5 mutations rejected.')
    print('CPU seconds', round(time.process_time()-start,4))

if __name__=='__main__':
    main()
