"""Generate *untrusted* Lean proofs. The mathematical checks run inside Lean."""
from pathlib import Path
import json, itertools
from links import encode, edges
from rows import layers
from separate import prove
from verify import check_low
D = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run with assertions enabled")
data = []
prices = []
M = [(0,) * 15]
for n, N in layers():
    data.extend(edges(M, N, n - 1))
    if 10 <= n <= 13:
        prices.extend(prove([(n, N)]))
    M = N
assert not M and len(data) == 5304 and sum(len(t) for _, _, t in data) == 42438
assert ''.join(json.dumps(r, separators=(',', ':')) + '\n' for r in prices) == (D / 'prices.jsonl').read_text()
print("Matched all 568 prices and reconstructed 42,438 arcs.")
num = {(n, w): i for i, (n, w, T) in enumerate(data)}
assert len(num) == len(data)


def size(m):
    return m.bit_count()


def mask(I):
    return sum(1 << i for i in I)


def mkprice(m, v):
    # The formal list permits rows through a full column. A penalty there
    # leaves the target unchanged, since no point can use that column.
    return f'({v[0]},[' + ','.join(str(c if size(M) != 7 else -500) for M, c in zip(m, v[1:])) + '])'


def candidate(n, m):
    low, b, sp = check_low(m, n)
    tests = [(mask(r), t + 1) for r, t in zip(low, sp)]
    for s in range(5, n - 4):
        for t in itertools.combinations(range(15), s):
            p = mask(t)
            if all(1 <= size(p & q) <= r for q, r in tests):
                yield p


def stops():
    for line in (D / 'prices.jsonl').read_text().splitlines():
        n, m, vs, v = json.loads(line)
        w = encode(m, n)
        pts = ','.join(str(p) for p in candidate(n, m))
        vseq = ','.join(f'({mask(x)},{mkprice(m,c)})' for x, c in vs)
        yield num[n, w], f'.many {n} {w} [{pts}] [{vseq}] {mkprice(m,v)} (by decide) (by decide +kernel)'


def match(name, content):
    if (D.parent / 'formal' / (name + '.lean')).read_text(encoding='utf-8') != content:
        raise ValueError('generated proof mismatch: ' + name)


def save(name, imports, statements):
    head = [f'import {n}' for n in imports] + [
        'namespace SmallSeven.Machine',
        'set_option maxRecDepth 6000',
        'set_option maxHeartbeats 8000000',
    ]
    match(name, '\n'.join(head + statements + ['end SmallSeven.Machine']) + '\n')


def node(i, S):
    n, w, T = data[i]
    L = ','.join(f'({a},{b},{c})' for a, b, c in T)
    stop = S.get(i, f'.few {n} {w} (by decide)')
    chain = ''.join(f'more z{num[n+1,c]} (' for a, b, c in T) + 'nil' + ')' * len(T)
    return f'theorem z{i} : Dead {n} {w} := .make {n} {w} [{L}] (by decide +kernel) ({stop}) ({chain})'


def book():
    S = dict(stops())
    groups = []
    g = []
    items = 0
    for i in reversed(range(len(data))):
        n, w, T = data[i]
        items += 12 + len(T)
        g.append(node(i, S))
        if items >= 4400 or (n >= 10 and len(g) >= 85) or i == 0:
            name = f'Index{len(groups):02}'
            base = 'Book' if not groups else groups[-1]
            save(name, [base], g)
            print(name, len(g), items)
            groups.append(name)
            g = []
            items = 0
    assert len(groups) == 29
    match('Proof', f'import {groups[-1]}\ntheorem SmallSeven.proof : SmallSeven.Machine.Dead 0 0 := SmallSeven.Machine.z0\n')
    print('Matched all 29 index files and Proof.lean.')
book()
