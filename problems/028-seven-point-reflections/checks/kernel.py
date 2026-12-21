"""Reconstruct the certificate for the minimum and the loss bound.
Compare all generated Lean sources without modifying them. The proof checks
each proposed reduction and the coverage independently in Lean.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
from time import process_time
from classify import charts, dbl, sub, plus, primitive, outputs, valid

if not __debug__:
    raise RuntimeError('Use without -O')


def mul(k, v):
    return tuple((k * x for x in v))


def split(A, v):
    i = next((j for j, x in enumerate(v) if x))
    M = tuple((sub(mul(v[i], x), mul(x[i], v)) for x in A))
    return (M, tuple((x[:i] + x[i + 1:] for x in M)))


def determinant(M):
    if len(M) == 1:
        return M[0][0]
    if len(M) == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return sum(((-1) ** i * x * determinant([r[:i] + r[i + 1:] for r in M[1:]]) for i, x in enumerate(M[0]) if x))


def frame(A):
    """Return an affine key and the same coordinates in original order."""
    d = len(A[0])
    best = 0
    record = None
    for o, *others in combinations(A, d + 1):
        U = [sub(x, o) for x in others]
        det = determinant(U)
        if not det or abs(det) < best:
            continue
        if abs(det) > best:
            best = abs(det)
            record = None
        bary = []
        for x in A:
            v = sub(x, o)
            w = tuple((determinant(U[:j] + [v] + U[j + 1:]) for j in range(d)))
            bary.append(mul(1 if det > 0 else -1, w + (det - sum(w),)))
        for order in permutations(range(d + 1), d):
            L = tuple((tuple((w[j] for j in order)) for w in bary))
            run = (tuple(sorted(L)), L)
            if record is None or run < record:
                record = run
    assert record is not None
    g = gcd(*(x for v in record[0] for x in v))
    return tuple((tuple((tuple((x // g for x in v)) for v in A0)) for A0 in record))


@lru_cache(None)
def box(B):
    """Find a short basis of integral linear forms on the generated lattice."""
    G = gcd(*(x * b - y * a for x, y in B for a, b in B))
    D = max((x for x, y in B))
    assert all((x in B for x in [(0, 0), (D, 0), (0, D)]))
    lines = []
    for i in range(31):
        for j in range(-30, 31):
            if not i and j <= 0:
                continue
            l = tuple((x * i + y * j for x, y in B))
            if any((z % D for z in l)):
                continue
            w = (max(l) - min(l)) // D
            if w <= 30:
                lines.append((w, tuple(((z - min(l)) // D for z in l)), i, j))
    L = sorted(lines)
    for r, u, i, j in L:
        for t, v, a, b in L:
            if abs(i * b - j * a) * G == D * D:
                X = tuple(zip(u, v))
                assert valid(X) and len(outputs(X)) > 36
                if t > 20:
                    assert r <= 20
                    return (tuple(((y, x) for x, y in X)), t, r)
                return (X, r, t)
    raise ArithmeticError(B)


def interpolation(S, Y):
    """A scaled map of the destination coordinates Y to the projected source S."""
    d = len(Y[0])
    for sel in combinations(range(7), d + 1):
        M = [(1,) + Y[i] for i in sel]
        den = determinant(M)
        if den:
            break
    else:
        raise ArithmeticError(S)
    T = []
    for j in range(d + 1):
        T.append(tuple((determinant([m[:j] + (S[i][k],) + m[j + 1:] for m, i in zip(M, sel)]) for k in range(len(S[0])))))
    g = gcd(den, *(x for v in T for x in v)) * (1 if den > 0 else -1)
    den //= g
    T = [tuple((i // g for i in v)) for v in T]
    for x, y in zip(S, Y):
        z = T[0]
        for coeff, u in zip(y, T[1:]):
            z = plus(z, mul(coeff, u))
        assert z == mul(den, x)
    return (den, T)


def raw(A):
    """Pair sums and extra uses of a source difference, with at most three old identities."""
    P = list(combinations(A, 2))
    O = P + [(y, x) for x, y in P]
    N = Counter((sub(x, y) for x, y in O))
    ex = []
    for a, b in O:
        v = sub(a, b)
        N[v] -= 1
        if N[v]:
            ex.append(v)
    S = [plus(x, y) for x, y in P]
    events = [sub(dbl(v), sub(x, y)) for v in ex for x, y in P]
    assert sum((not any(r) for r in events)) <= 3
    return [sub(x, y) for x, y in combinations(S, 2)] + events


def choose(A):
    """Order the ten survival requirements by their number of feasible successors."""
    u, v, *B = A
    best = None
    for k, (s, t) in enumerate([(u, v), (v, u)]):
        for j, x in enumerate(B):
            r = [sub(sub(dbl(s), x), sub(dbl(a), b)) for a in [t] + B for b in B]
            if not all((any(row) for row in r)):
                continue
            n = sum((valid(split(A, q)[1]) for q in set(map(primitive, r))))
            best = min(best, (n, 2 + k * 5 + j, r)) if best is not None else (n, 2 + k * 5 + j, r)
    assert best is not None
    return best[1:]


def blocks(A):
    """Index rows forcing a forbidden progression or coincidence by three labels."""
    B = {}
    for i, j, k in product(range(7), repeat=3):
        if i == j:
            continue
        v = sub(sub(dbl(A[i]), A[j]), A[k])
        assert any(v)
        B.setdefault(primitive(v), 49 * i + 7 * j + k)
    return B


def children(A, thin):
    """Give each row a trivial conflict or a link with an exact affine transfer."""
    mode, rows = choose(A) if thin else (1, raw(A))
    bad = blocks(A)
    slots = {}
    addresses = []
    for v in rows:
        if not any(v):
            addresses.append(0)
            continue
        r = primitive(v)
        if r in bad:
            addresses.append(bad[r])
            continue
        if r not in slots:
            slots[r] = len(slots)
        addresses.append(343 + slots[r])
    edges = []
    for v in slots:
        S, C = split(A, v)
        assert valid(C)
        K, Y = frame(C)
        if len(v) == 4:
            D = (Y, True) if thin else (K, False)
        else:
            D = box(K)
            Y = tuple((D[0][K.index(y)] for y in Y))
        d, M = interpolation(S, Y)
        edges.append((v, D, d, M))
    return ((A, mode), edges, addresses)


def prepare():
    T = charts()
    both = [children(A, False) for A in T]
    A = T[0]
    both.append(children(A[4:6] + A[:4] + A[6:], True))
    middle = sorted({e[1] for _, E, _ in both for e in E})
    mids = [children(A, f) for A, f in middle]
    ends = sorted({e[1] for _, E, _ in mids for e in E})
    return (ends, mids, both)


def report(ends, mids, roots):
    print('roots, middle, planes', len(roots), len(mids), len(ends))
    print('modes', Counter((n[1] for n, E, k in mids)))
    for stage in (roots, mids):
        print('edges', sum((len(E) for n, E, k in stage)), 'rows', sum((len(k) for n, E, k in stage)), 'largest', max((len(E) for n, E, k in stage)))
    print('plane slopes', sum((1 for X, w, h in ends for i in range(3 * h + 1) for j in range(0 if i == 0 else -3 * w, 3 * w + 1) if gcd(i, j) == 1)), 'generic min', min((len(outputs(X)) for X, w, h in ends)), 'largest width and height', max((w for X, w, h in ends)), max((h for X, w, h in ends)))


def vec(x):
    assert len(x) <= 4
    return '(' + ','.join(map(str, x + (0,) * (4 - len(x)))) + ')'


def ls(entries):
    return '[' + ','.join(entries) + ']'


def region(n):
    A, mode = n
    return '(' + ls(map(vec, A)) + ',' + str(mode) + ')'


def lf(link, indices):
    v, D, den, M = link
    cols = [vec(x) for x in M] + ['O'] * (4 - len(M))
    return '⟨' + ','.join([vec(v), str(indices[D]), str(den), *cols]) + '⟩'


def encode(name, source, next_table, ids):
    _, E, keys = source
    links = ',\n    '.join((lf(e, ids) for e in E))
    return f'def data{name} : ProofData :=\n  ([{links}],\n   {ls(map(str, keys))})\n\ntheorem ok{name} : verify {next_table} {name} data{name} = true := by decide +kernel\n'


def groups(X, n):
    return [X[i:i + n] for i in range(0, len(X), n)]


seen = set()


def compare(name, source):
    """The checked files omit development diagnostics and trailing whitespace."""
    target = Path(__file__).resolve().parents[1] / 'formal' / (name + '.lean')
    clean = '\n'.join((line.rstrip() for line in source.splitlines() if not line.startswith(('#print axioms', '#check ')))).strip() + '\n'
    if name in seen or target.read_bytes() != clean.encode('utf-8'):
        raise ValueError('duplicate or modified generated certificate: ' + name)
    seen.add(name)


def complete(tool):
    directory = Path(__file__).resolve().parents[1] / 'formal'
    expected = {p.stem for p in directory.glob('*.lean') if ('Generated by ' + tool + '.py.').encode() in p.read_bytes()}
    if seen != expected or not expected:
        raise ValueError('module coverage mismatch', sorted(seen ^ expected))
    print('Reconstructed', len(seen), 'files from', tool + '.py')


def compare_block(name, imports, content):
    source = ''.join(('import ' + s + '\n' for s in imports)) + '\n-- Generated by kernel.py. Every reduction is checked in Lean.\nnamespace Route7.Book\nset_option maxRecDepth 64000\nset_option maxHeartbeats 0\n\n' + '\n'.join(content) + '\nend Route7.Book\n'
    compare(name, source)


def chunks(xs):
    return groups(xs, 12)


def label(prefix, i):
    return prefix + str(i).zfill(2)


def atlas(ends, mids, roots):
    parts = chunks(ends)
    definitions = []
    for i, L in enumerate(parts):
        points = ['(' + ls((f'({x},{y})' for x, y in A)) + f',{r},{t})' for A, r, t in L]
        definitions.append(f"def {label('B', i)} : List ZoneSeven.Box :=\n  [" + ',\n   '.join(points) + ']\n')
    definitions.append('def planesList : List Region :=\n  ' + ' ++\n  '.join((f"{label('B', i)}.map last" for i in range(len(parts)))) + '\n')
    for j, (n, _, _) in enumerate(mids):
        definitions.append('def ' + label('N', j) + ' : Region := ' + region(n))
    definitions.append('def middleList : List Region :=\n  ' + ls((label('N', i) for i in range(len(mids)))) + '\n')
    for j, (n, _, _) in enumerate(roots):
        definitions.append('def ' + label('R', j) + ' : Region := ' + region(n))
    compare_block('SevenAtlas', ['SevenCert'], definitions)


def cards(ends, mids, roots):
    ids = dict(zip(ends, range(len(ends))))
    child = dict(zip(sorted({e[1] for _, E, _ in roots for e in E}), range(len(mids))))
    blocks = []
    for i in range(len(chunks(ends))):
        name = label('B', i)
        blocks.append(f'theorem ok{name} : {name}.all ZoneSeven.planeCheck = true := by decide +kernel\n')
    middle = [encode(label('N', i), m, 'planesList', ids) for i, m in enumerate(mids)]
    top = [encode(label('R', i), r, 'middleList', child) for i, r in enumerate(roots)]
    return (blocks, middle, top)


def pilot(ends, mids, roots):
    """Emit one batch from each level. The remaining modules use the same tests."""
    atlas(ends, mids, roots)
    P, M, T = cards(ends, mids, roots)
    compare_block('SevenFirst', ['SevenAtlas'], [P[0], M[10], T[0], '#print axioms okB00\n#print axioms okN10\n#print axioms okR00'])


def contact():
    """The two minority labels are the inner points of the pattern 0,1,3,4."""
    A = charts()[2]
    R = children((A[1], A[2], A[0], A[3], *A[4:]), True)
    cols = sorted({e[1] for e in R[1]})
    M = [children(*x) for x in cols]
    B = sorted({e[1] for _, E, _ in M for e in E})
    print('both contacts')
    report(B, M, [R])
    ids = dict(zip(B, range(len(B))))
    child = dict(zip(cols, range(len(cols))))
    points = ['(' + ls((f'({x},{y})' for x, y in A)) + f',{r},{t})' for A, r, t in B]
    section = ['def extra : List ZoneSeven.Box :=\n  [' + ',\n   '.join(points) + ']\n', 'def endContact := extra.map last', 'theorem extraOK : extra.all ZoneSeven.planeCheck = true := by decide +kernel\n']
    mid = 'nothing'
    for i, m in enumerate(M):
        n = label('C', i)
        section.extend(['def ' + n + ' : Region := ' + region(m[0]), encode(n, m, 'endContact', ids)])
    section.append('def touchList : List Region := ' + ls((label('C', i) for i in range(len(M)))))
    section.append('def R04 : Region := ' + region(R[0]))
    section.append(encode('R04', R, 'touchList', child))
    compare_block('SevenTouch', ['SevenCert'], section)
    for i in reversed(range(len(M))):
        mid = '(prepend (visit ok' + label('C', i) + ' (planes extraOK))\n    ' + mid + ')'
    return ['theorem touchAll : done touchList :=\n   ' + mid, 'theorem safeR04 : Safe R04 := visit okR04 touchAll\n#print axioms safeR04']


def export(ends, mids, roots):
    pilot(ends, mids, roots)
    P, M, T = cards(ends, mids, roots)
    elements = [*M[:10], *M[11:], *T[1:]]
    names = []
    for i, group in enumerate(groups(P[1:], 3)):
        name = label('SevenBlock', i)
        names.append(name)
        compare_block(name, ['SevenAtlas'], group + elements[4 * i:4 * i + 4])
    if len(elements) > 4 * len(names):
        names.append('SevenTail')
        compare_block('SevenTail', ['SevenAtlas'], elements[4 * (len(names) - 1):])
    plane = '(planes okB00)'
    for i in range(1, len(P)):
        plane = '(concatenate ' + plane + '\n     (planes ok' + label('B', i) + '))'
    body = ['theorem allPlanes : done planesList :=\n    ' + plane, '\ntheorem prepend {D : Region} {L : List Region} (x : Safe D) (y : done L) : done (D::L) := by\n  intro E h\n  rcases List.mem_cons.mp h with rfl|h\n  · exact x\n  · exact y _ h\n\ntheorem nothing : done [] := by intro D h; cases h\n']
    mid = 'nothing'
    for i in reversed(range(len(M))):
        mid = '(prepend (visit ok' + label('N', i) + ' allPlanes)\n    ' + mid + ')'
    body.append('theorem allMiddle : done middleList :=\n    ' + mid + '\n')
    for i in range(len(T)):
        n = label('R', i)
        body.append(f'theorem safe{n} : Safe {n} := visit ok{n} allMiddle\n#print axioms safe{n}')
    body.extend(contact())
    compare_block('SevenAssembly', ['SevenSound', 'SevenTouch', 'SevenFirst'] + names, body)
    print(len(names), 'remaining packet modules, then SevenAssembly')


if __name__ == '__main__':
    t0 = process_time()
    stage = prepare()
    report(*stage)
    export(*stage)
    complete('kernel')
    print('CPU seconds', process_time() - t0)
