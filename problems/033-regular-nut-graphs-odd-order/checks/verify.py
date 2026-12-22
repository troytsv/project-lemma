"""Finite checks on Regular Nut Graphs of Odd Order.

Run with Python 3.10+ and assertions enabled. No external dependencies.
All positive examples have a full integer kernel profile and one less pivot
than vertices modulo a prime. For a negative example we exhibit several
linearly independent integer kernel vectors, independent of modular rank.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, prod


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def rank(matrix, p):
    pivots = {}
    for row in matrix:
        while (j := next((i for i, x in enumerate(row) if x % p), None)) is not None:
            if j not in pivots:
                scale = pow(row[j], -1, p)
                pivots[j] = [(i, x*scale % p) for i, x in enumerate(row) if x % p]
                break
            scale = row[j] % p
            for i, x in pivots[j]:
                row[i] -= x * scale
    return len(pivots)


def adjacency_rank(V, rows, axis, p):
    """Change basis in one coordinate of the actual adjacency matrix."""
    n = len(rows)
    assert prime(p)
    if axis is None:
        d = 1
        order = list(range(n))
    else:
        d = 1 + max(v[axis] for v in V)
        order = sorted(range(n), key=lambda i: (V[i][:axis]+V[i][axis+1:], V[i][axis]))
    at = {i: j for j, i in enumerate(order)}
    assert (p-1) % d == 0 and n % d == 0
    z = next(u for u in range(1,p) if pow(u,d,p) == 1
             and len({pow(u,e,p) for e in range(d)}) == d)
    # Translation by one must give every row in the block, including wrap.
    def shift(i):
        j,k = divmod(at[i], d)
        return order[j*d+(k+1)%d]

    for i,row in enumerate(rows):
        assert {shift(j) for j in row} == rows[shift(i)]
    r = 0
    for k in range(d):
        weights = [pow(z,k*j,p) for j in range(d)]
        matrix = []
        for i in order[::d]:
            row = [0]*(n//d)
            for j in rows[i]:
                row[at[j]//d] += weights[at[j]%d]
            matrix.append(row)
        r += rank(matrix,p)
    if n <= 225:
        assert r == rank(([int(j in row) for j in range(n)] for row in rows),p)
    return r


def orbits(items, permutations):
    todo = set(items)
    sizes = []
    while todo:
        queue = [todo.pop()]
        for obj in queue:
            for perm in permutations:
                image = tuple(sorted(perm[i] for i in obj))
                if image in todo:
                    todo.remove(image)
                    queue.append(image)
        sizes.append(len(queue))
    return sorted(sizes)


def two_distances(rows, f):
    """Use only vertex numbers, neighbours and kernel magnitudes."""
    right = {i for i,a in enumerate(f) if abs(a) > 1}
    left = set(range(len(f))) - right
    assert all(len(rows[v] & right) == 2 for v in right | left)

    def cycle_distances(u):
        queue = [u]
        dist = {u: 0}
        for v in queue:
            for w in rows[v] & right:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    queue.append(w)
        return dist

    d = {v: cycle_distances(v) for v in right}
    mid,near,across = {},set(),set()
    for v in left:
        a,b = rows[v] & right
        near.add(d[a][b])
        # On an odd cycle the unique equidistant vertex is the modular midpoint.
        mid[v], = [w for w in d[a] if d[a][w] == d[b][w]]
    for u in left:
        for v,w in combinations(rows[u] & left,2):
            if mid[v] != mid[w] and mid[w] in d[mid[v]]:
                across.add(d[mid[v]][mid[w]])
    a, = near
    b, = across
    return a,b

def check(h,q,r,t,b, *, B=1,w=1,lam=1,grid=False,defect=1):
    """Label 0 is the right side. With w=1 the last coordinate is trivial."""
    x = h-1
    assert h%2 == q%2 == r%2 == 1 and min(q,r) >= 3
    if grid:
        assert (h,t,b,w) == (3,1,1,1)
        H = {1,q-1}
    else:
        assert prime(q) and (q-1)%x == 0 and r >= 5
        assert 0 < 2*t < r and 0 < 2*b < r
        H = {i for i in range(1,q) if pow(i,x,q) == 1}
    if w == 1:
        assert B == 1 and (grid or h >= 5)
        U = {0}
    else:
        assert prime(w) and 8*B*B < w and (w-1)%B == 0
        assert q>h and w != q and gcd(r,w*q) == 1 and 0 < lam < w
        U = {i for i in range(1,w) if pow(i,B,w) == 1}
        assert (lam in {s*u%w for u in U for s in (-1,1)}) == (defect == w)
    assert len(H) == x and len(U) == B

    V = list(product(range(h),range(q),range(r),range(w)))
    ids = {v:i for i,v in enumerate(V)}
    n = len(V)
    rows = [set() for v in V]

    def edge(v,u):
        i,j = ids[v],ids[u]
        assert i != j and j not in rows[i] and i not in rows[j]
        rows[i].add(j)
        rows[j].add(i)


    # Only forward internal steps are needed for undirected edges.
    for v in V:
        l,i,z,a = v
        for u in U:
            if l == 0:
                edge(v, (0,i,(z+1)%r,(a+u)%w))
            else:
                for k in H:
                    edge(v, (l,(i+k)%q,(z+t)%r,(a+u)%w))
                for s in (-1,1):
                    if grid:
                        edge(v, (0,(i+s)%q,z,0))
                    else:
                        edge(v, (0,i,(z+s*b)%r,(a+s*lam*u)%w))
    f = [1 if v[0] else -x for v in V]

    def null(g):
        return all(sum(g[j] for j in row) == 0 for row in rows)

    assert null(f) and all(f)
    assert all(len(row) == 2*h*B and sum(f[i]<0 for i in row) == 2*B for row in rows)

    generators = [
        lambda l,i,z,a: (l,(i+1)%q,z,a),
        lambda l,i,z,a: (l,i,(z+1)%r,a),
        lambda l,i,z,a: (l,i,-z%r,-a%w),
        lambda l,i,z,a: (l%x+1 if l else 0,i,z,a)]
    if w > 1:
        generators.append(lambda l,i,z,a: (l,i,z,(a+1)%w))
    generators.extend((lambda l,i,z,a,u=u:(l,u*i%q,z,a)) for u in sorted(H-{1}))
    generators.extend((lambda l,i,z,a,u=u:(l,i,z,u*a%w)) for u in sorted(U-{0,1}))
    moves = [[ids[g(*v)] for v in V] for g in generators]
    for perm in moves:
        assert len(set(perm)) == n
        for i,row in enumerate(rows):
            assert {perm[j] for j in row} == rows[perm[i]]

    vo = orbits(((i,) for i in range(n)), moves)
    eo = orbits(((i,j) for i,row in enumerate(rows) for j in row if i<j), moves)
    m = q*r*w
    assert vo == [m,x*m] and eo == [m*B,2*x*m*B,x*x*m*B]
    axis = 3 if w>1 else (1 if not grid else None)
    modulus = w if w>1 else (q if not grid else 1)
    p = next(j for j in range(1009,5000) if (j-1)%modulus == 0 and prime(j))
    rk = adjacency_rank(V,rows,axis,p)
    print(('grid' if grid else 'steps'), (h,q,r,t,b,B,w,lam),
          'order',n,'degree',2*h*B,'generator orbits',vo,eo,'rank',rk,'mod',p)
    if defect > 1:
        # Kernels with disjoint nonempty supports give a real upper rank bound.
        pos = 3 if w>1 and defect == w else 2
        for j in range(defect):
            g = [f[i] if v[pos]%defect == j else 0 for i,v in enumerate(V)]
            assert any(g) and not all(g) and null(g)
        assert rk == n-defect
        return None
    assert rk == n-1
    # A permutation preserving the kernel line preserves absolute entries.
    # Since there are two magnitudes, none of these orbits can merge.
    seen = {0}
    queue = [0]
    for i in queue:
        for j in rows[i]-seen:
            seen.add(j)
            queue.append(j)
    assert len(seen) == n
    if not grid and w == 1:
        if (h,q,r,t,b) == (17,17,5,1,2):
            apex = ids[1,1,0,0]
            for z,zs in [(1,{3,4}),(4,{1,2})]:
                i = ids[1,0,z,0]
                assert apex in rows[i]
                assert {V[j] for j in rows[i] if f[j] < 0} == {(0,0,y,0) for y in zs}
        # Change every vertex name by an invertible affine permutation.
        pmap = [(2*i+5)%n for i in range(n)]
        R,F = [None]*n,[None]*n
        for i,row in enumerate(rows):
            R[pmap[i]] = {pmap[j] for j in row}
            F[pmap[i]] = f[i]
        distances = two_distances(R,F)
        assert distances == (min(2*b,r-2*b),min(2*t,r-2*t))
        return distances
    return True


def arithmetic():
    numbers = {}
    for r in range(1,106,2):
        ps = [p for p in range(3,r+1,2) if r%p == 0 and prime(p)]
        fraction = prod((1-Fraction(4,p*p) for p in ps),start=Fraction(1))
        formula = (r*r*fraction-2*r+1)/4
        direct = sum(gcd(r,t*t-1,b*b-1) == 1
                     for t,b in product(range(1,r//2+1),repeat=2))
        assert formula == direct and (r-1)*(r-3) <= 12*direct
        assert r<5 or r*r <= 40*direct
        numbers[r] = direct
    assert [numbers[r] for r in (1,3,5,9)] == [0,0,3,7]
    t,b = 4,2
    assert all(x%9 not in (1,8) for x in (t,b)) and (t%3,b%3) == (1,2)
    assert gcd(9,t*t-1,b*b-1) == 3

    ps = [3,5,7,11,13]
    length = prod(ps)
    mins = Counter(2*next(p for p in ps+[17] if 17*(2*i+1)%p == 0)
                   for i in range(length))
    assert mins == {6:5005,10:2002,14:1144,22:624,26:480,34:5760}
    assert Fraction(mins[34],length) == Fraction(384,1001)

    def through_ten(n):
        return [d for d in range(2,11,2) if gcd(n,d) > 1]

    pairs = [(through_ten(2*i+1),through_ten(2*i+3)) for i in range(15)]
    assert [sum(bool(pair[j]) for pair in pairs) for j in (0,1)] == [7,7]
    rows = {(2*i+1)%15:(a,b) for i,(a,b) in enumerate(pairs) if a and b}
    assert rows == {3:([6],[10]),10:([10],[6])}
    assert Fraction(len(rows),15) != Fraction(7,15)**2
    print('Counts agree through r = 105. Frequencies 384/1001 and 2/15.')


def main():
    if not __debug__:
        raise SystemExit("Please run without -O or PYTHONOPTIMIZE.")
    arithmetic()
    for q,r in [(3,3),(3,9)]:
        assert check(3,q,r,1,1,grid=True)
    assert check(5,5,5,1,2) == (1,2)  # q divides r
    assert check(5,5,9,3,4) == (1,3)
    assert check(5,5,9,4,2,defect=3) is None
    table = {(1,2):(1,2), (2,1):(2,1), (2,2):(1,1)}
    for (t,b),distances in table.items():
        assert check(17,17,5,t,b) == distances
    assert len(set(table.values())) == 3
    assert check(17,17,5,1,1,defect=5) is None
    assert check(3,5,7,2,1,w=11,lam=2)
    assert check(3,5,7,2,1,w=11,lam=1,defect=11) is None
    assert check(3,5,7,2,1,w=37,B=2,lam=2)
    print('PASS 9 positive graphs, 3 rejected graphs and all arithmetic checks.')


if __name__ == "__main__":
    main()
