"""Independent checks on literal graphs.  Python 3.10+, standard library only.

Run without arguments for all examples and rejected alterations.  No search.
The only modular rank inference is a lower bound over the rationals.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd, isqrt, lcm
from pathlib import Path
import json
import re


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


class Graph:
    """Vertices are (cell, coordinate) in cell-major order."""
    def __init__(self, n, m, t, profile):
        self.n, self.m, self.t = n, m, t
        self.vertices = range(n*(m+t))
        self.weights = [profile[0]]*(n*m) + [profile[1]]*(n*t)
        self.rows = [set() for _ in self.vertices]
        self.moves = []

    def join(self, i, j):
        assert i != j and j not in self.rows[i]
        self.rows[i].add(j)
        self.rows[j].add(i)

    def perm(self, f):
        self.moves.append([self.n*a+b for a,b in (f(*divmod(v,self.n)) for v in self.vertices)])

    def verify_action(self,marked=True):
        n = self.n
        preserved = all(p[i]//n == p[i-i%n]//n for p in self.moves for i in self.vertices)
        assert preserved == marked
        for p in self.moves:
            assert sorted(p) == list(self.vertices)
            for i in self.vertices:
                assert {p[j] for j in self.rows[i]} == self.rows[p[i]]
        # The point and edge actions are checked on literal, unordered edges.
        def orbits(points, act):
            todo = set(points)
            sizes = []
            while todo:
                queue = [todo.pop()]
                for v in queue:
                    for p in self.moves:
                        w = act(p, v)
                        if w in todo:
                            todo.remove(w)
                            queue.append(w)
                sizes.append(len(queue))
            return sorted(sizes)

        v = orbits(self.vertices, lambda p,i:p[i])
        def edge(p,e):
            i,j = p[e[0]],p[e[1]]
            return (i,j) if i<j else (j,i)
        e = orbits(((i,j) for i in self.vertices for j in self.rows[i] if i<j), edge)
        assert v == sorted([n*self.m,n*self.t])
        degrees = sorted(Counter(map(len,self.rows)).items())
        # Different degrees force all graph symmetries to preserve the two
        # sides. Both internal edge types and the cross type occur.
        assert len(degrees) == 2 and len(e) == 3
        split = n*self.m
        kinds = Counter((i>=split)+(j>=split) for i in self.vertices for j in self.rows[i] if i<j)
        assert len(kinds) == 3 and sorted(kinds.values()) == e
        return v,e,degrees

    def check_rank(self):
        n = self.n
        if n <= 3 or not prime(n):
            p = 1009
            rows = [[int(j in self.rows[i]) for j in self.vertices] for i in self.vertices]
            return rank(rows,p),p
        # Independently check every physical row before changing basis.
        def shift(i):
            return i-i%n+(i+1)%n
        for i in self.vertices:
            assert {shift(j) for j in self.rows[i]} == self.rows[shift(i)]
        p = next(n*k+1 for k in range(1,1000) if n*k+1>100 and prime(n*k+1))
        z = next(a for a in range(2,p) if pow(a,n,p)==1)
        assert len({pow(z,i,p) for i in range(n)}) == n
        total = 0
        for k in range(n):
            weights = [pow(z,k*j,p) for j in range(n)]
            a = []
            for i in range(0,len(self.vertices),n):
                row = [0]*(self.m+self.t)
                for j in self.rows[i]:
                    row[j//n] += weights[j%n]
                a.append(row)
            total += rank(a,p)
        return total,p

    def audit(self,marked=True):
        assert all(self.weights)
        assert all(sum(self.weights[j] for j in r)==0 for r in self.rows)
        v,e,d = self.verify_action(marked)
        r,p = self.check_rank()
        assert r == len(self.vertices)-1
        return dict(order=len(self.vertices),degrees=d,vertex_orbits=v,edge_orbits=e,
                    rank=r,prime=p)


def exceptional(false_rule=False):
    # Work directly on matchings and cycles, without the published array.
    letters = tuple(range(5))
    even = [a for a in permutations(letters)
            if sum(a[i]>a[j] for i,j in combinations(letters,2))%2==0]
    def mul(a,b):
        return tuple(a[i] for i in b)
    def inv(a):
        return tuple(a.index(i) for i in letters)
    def conj(a,b):
        return mul(mul(a,b),inv(a))
    def order(b):
        t = b
        k = 1
        while t != letters:
            t = mul(t,b)
            k += 1
        return k
    def match(i,b):
        pair = frozenset((b[i],inv(b)[i]))
        return frozenset((pair, frozenset(letters)-{i}-pair))
    def apply(a,M):
        return frozenset(frozenset(a[i] for i in q) for q in M)
    def omit(M):
        return next(iter(set(letters).difference(*M)))
    c = (1,2,3,4,0)
    d = (0,2,3,1,4)
    cycles = sorted({conj(a,c) for a in even})
    m0 = match(0,c)
    pairs = {(apply(a,m0),apply(a,apply(d,m0))) for a in even}
    nxt = dict(pairs)
    assert len(cycles)==12 and len(nxt)==len(pairs)==15
    assert all(omit(nxt[x])==omit(x) and nxt[x]!=x and nxt[nxt[nxt[x]]]==x for x in nxt)
    # A lexicographic phase-zero choice at each letter.
    base = [min((x for x in nxt if omit(x)==i),
                key=lambda M:sorted(sorted(q) for q in M)) for i in letters]
    left = [y for x in base for y in (x,nxt[x],nxt[nxt[x]])]
    right = list(product(cycles,range(3)))
    g = Graph(3,5,12,(1,-1))
    for i,j in combinations(range(15),2):
        if omit(left[i]) != omit(left[j]):
            g.join(i,j)
    for i,j in combinations(range(36),2):
        b,r = right[i]
        a,s = right[j]
        if r==s and order(mul(b,inv(a)))==(5 if false_rule else 3):
            g.join(15+i,15+j)
    for j,(b,h) in enumerate(right):
        for i in letters:
            x = match(i,b)
            for _ in range(h):
                x = nxt[x]
            g.join(left.index(x),15+j)
    for a in (c,d):
        g.moves.append([left.index(apply(a,x)) for x in left]+
                       [15+right.index((conj(a,b),h)) for b,h in right])
    g.perm(lambda i,h:(i,(h+1)%3))
    if not false_rule:
        # Reconcile the independent graph with the actual constructor.
        source = (Path(__file__).resolve().parents[1]/'formal/NutOrderThree.lean').read_text(encoding='utf8')
        def numbers(a,b):
            return list(map(int,re.findall(r'\d+',source.split(a,1)[1].split(':=',1)[1].split(b,1)[0])))
        assert numbers('def offset','def mask') == [left.index(match(i,b))%3
               for i in letters for b in cycles]
        assert numbers('def mask','def opp') == [sum(1<<j for j in range(12)
               if 15+3*j in g.rows[15+3*i]) for i in range(12)]
        assert numbers('def opp','def link') == [cycles.index(inv(b)) for b in cycles]
        assert 15 not in g.rows[0] and 15 in g.rows[1]
        for perm, name in zip(g.moves[:2], ('five','three'), strict=True):
            alpha = [perm[3*i]//3 for i in letters]
            e = [perm[3*i]%3 for i in letters]
            beta = [perm[15+3*i]//3-5 for i in range(12)]
            assert numbers('def '+name, 'theorem '+name+'_ok') == alpha + e + beta
            assert all(perm[3*i+j] == 3*alpha[i]+(j+e[i])%3
                       for i,j in product(letters,range(3)))
            assert all(perm[15+3*i+j] == 15+3*beta[i]+j
                       for i,j in product(range(12),range(3)))
        for i,j in product(g.vertices, repeat=2):
            shared = g.rows[i] & g.rows[j]
            if max(i,j)<15:
                assert sum(w>=15 for w in shared) == 12*(i==j)+4*(i//3!=j//3)
            elif i<15<=j:
                assert sum(w>=15 for w in shared) == 2-int(j in g.rows[i])
            elif min(i,j)>=15 and i%3==j%3:
                b = cycles[(i-15)//3]
                a = cycles[(j-15)//3]
                assert sum(w>=15 for w in shared) == 3*(i==j)+2-2*(inv(b)==a)
    return g

def four(n, u=None, wrong=False):
    """One left label, sixteen right labels, and an index graph of degree four."""
    g = Graph(n, 1, 16, (-4, 1))
    if u is None:
        a = generator(n, 4)
        steps = [pow(a, i, n) for i in range(4)]
        index = [[(i+z) % n for z in steps] for i in range(n)]
        g.perm(lambda x, i: (x, (i+1) % n))
        g.perm(lambda x, i: (x, a*i % n))
    else:
        v = n//u
        assert u*v == n and min(u,v)>1 and u%2 and v%2
        scan = list(product(range(u), range(v)))
        index = [[scan.index(((x+i)%u,(y+j)%v)) for i in (1,-1) for j in (1,-1)]
                 for x,y in scan]
        for axis, sign in product((0, 1), (-1, 1)):
            def move_index(i):
                z = list(scan[i])
                z[axis] = (sign*z[axis]+int(sign>0)) % (u, v)[axis]
                return scan.index(tuple(z))
            g.perm(lambda label, i: (label, move_index(i)))
    g.perm(lambda label, i: (0 if not label else label%16+1, i))
    for i in range(n):
        for b in range(1,17):
            g.join(i,b*n+i)
        for j in index[i]:
            if j>i:
                for a in range(17):
                    targets = range(1,17) if wrong and a else [a]
                    for b in targets:
                        g.join(a*n+i,b*n+j)
    return g


def generator(p, k):
    assert prime(p) and k > 0 and (p-1) % k == 0
    for a in range(1, p):
        if pow(a,k,p) == 1 and len({pow(a,i,p) for i in range(k)}) == k:
            return a
    raise AssertionError("missing generator")


def oriented(p,k,wrong_swap=False):
    a = generator(p,k)
    slopes = [pow(a,i,p) for i in range(k)]
    if k==3:
        m,t,r=9,8,8
        def rel(x,y): return x!=y
        def inc(x,y): return x!=y
    elif k==5:
        pairs=list(combinations(range(6),2))
        m,t,r=15,2,6
        def rel(x,y): return set(pairs[x]).isdisjoint(pairs[y])
        def inc(x,y): return True
    elif k==7:
        m,t,r=3,14,2
        def rel(x,y): return x!=y
        def inc(x,y): return (x+y)%7 in (1,2,4)
    else:
        assert k==13
        m,t,r=13,4,4
        def rel(x,y): return (y-x)%13 in {1,5,8,12}
        def inc(x,y): return x==y
    g=Graph(p,m,t,(t,-r))
    b=t//2
    for i in range(p):
        for x,y in combinations(range(m),2):
            if rel(x,y): g.join(x*p+i,y*p+i)
        for x in range(m):
            for y in range(t): g.join(x*p+i,(m+y)*p+i)
        for x in range(b):
            for y in range(b):
                if inc(x,y):
                    for h in slopes:
                        g.join((m+x)*p+i,(m+b+y)*p+(i+h)%p)
    g.perm(lambda x,i:(x,(i+1)%p))
    g.perm(lambda x,i:(x,a*i%p))
    def swap(j):
        return 1-j if j in (0,1) else j
    if k==5:
        for f in (lambda j:(j+1)%6,swap):
            g.perm(lambda x,i:(pairs.index(tuple(sorted(f(t) for t in pairs[x]))) if x<m else x,i))
    else:
        g.perm(lambda x,i:((x+1)%m if x<m else x,i))
        g.perm(lambda x,i:((5*x)%13 if k==13 and x<m else swap(x) if x<m else x,i))
    g.perm(lambda x,i:(x if x<m else x+b if x<m+b else x-b,i if wrong_swap else -i%p))
    def move(x):
        if x<m: return x
        if x<m+b: return m+(x-m+1)%b
        return m+b+(x-m-b+(-1 if k==7 else 1))%b
    g.perm(lambda x,i:(move(x),i))
    if k==7:
        g.perm(lambda x,i:(x if x<m else x-(x-m)%7+2*((x-m)%7)%7,i))
    if k==3:
        g.perm(lambda x,i:(x if x<m else x-(x-m)%4+swap((x-m)%4),i))
    return g


def separation():
    # 029, section 2. Use the rotation on the 17 points and on all their
    # pairs. The cells here have order 17, not 167.
    pts = list(product(range(3),range(3),combinations(range(6),2)))
    sides = list(product(range(1,9),range(4)))
    m,t = len(pts),len(sides)
    g = Graph(17,m,t,(-1,3))
    def pair(v):
        b,i = divmod(v-17*m,17)
        return frozenset((i,(i+sides[b][0])%17))
    def pair_vertex(z,c):
        i,j = sorted(z)
        if j-i>8:
            i,j = j,i
        return (m+sides.index(((j-i)%17,c)),i)
    for a,(u,c,b) in enumerate(pts):
        for j,(w,d,e) in enumerate(pts):
            if j>a and u==w and c!=d and set(e).isdisjoint(b):
                for i,k in permutations(range(17),2):
                    g.join(17*a+i,17*j+k)
    right = list(range(17*m,17*(m+t)))
    for v in right:
        for i in pair(v):
            for j in range(m):
                g.join(v,17*j+i)
    for v,w in combinations(right,2):
        if sides[v//17-m][1]!=sides[w//17-m][1] and len(pair(v)&pair(w))==1:
            g.join(v,w)
    def swap(i):
        return 1-i if i<2 else i
    g.perm(lambda i,j:(i,(j+1)%17))
    g.perm(lambda i,j:(i,swap(j)) if i<m else
           pair_vertex(map(swap,pair(17*i+j)),sides[i-m][1]))
    for k in (0,1,2,3):
        for f in (lambda i:(i+1)%[3,3,6,4][k],swap):
            def p(i,j):
                if i<m and k<3:
                    x=list(pts[i])
                    x[k] = f(x[k]) if k<2 else tuple(sorted(map(f,x[k])))
                    i=pts.index(tuple(x))
                if i>=m and k==3:
                    b,c=sides[i-m]
                    i=m+sides.index((b,f(c)))
                return i,j
            g.perm(p)
    assert m+t==167 and all(size%167 for size in (17*m,17*t))
    return g


def negative_checks():
    bad = exceptional(True)
    h = [int(i>=15)*({1:-1,2:1,3:-1,6:1}.get((i-15)//3,0)) for i in bad.vertices]
    assert any(h) and not all(h)
    assert all(sum(h[j] for j in r)==0 for r in bad.rows)
    assert any(sum(bad.weights[j] for j in r)!=0 for r in bad.rows)
    # Replacing identity by an all-ones matrix makes actual columns coincide.
    twin = four(5,wrong=True)
    assert twin.rows[5]==twin.rows[10]
    # Reject a false claim of equal-cell symmetry from a mere balance equation.
    assert 4*4 == 1*16
    assert all(pow(i,4,23)!=1 or i in (1,22) for i in range(1,23))
    return 'wrong right relation: supported kernel; filled labels: twin vertices; 23: no fourth-root index'


def small_table():
    raw=[]
    for m in range(1,9):
        t=17-m
        for r in range(1,max(m,2)):
            for s in range(1,t):
                if m*t and (44*r*s)%(m*t)==0:
                    raw.append((m,t,r,s))
    def why(m,r):
        a=m-r-1
        if r>1 and a>0 and r>a*(a-1):
            return 'complement'
        if m==11 and 10%r:
            return 'prime degree'
        if m==16 and r in (4,8):
            return 'dyadic'
        return None
    assert all(why(m,r) or why(t,s) for m,t,r,s in raw)
    return dict(raw=len(raw),after_parity=[x for x in raw if all(v==1 or u*v%2==0
                                    for u,v in zip(x[:2],x[2:]))])



def arith():
    cases=[]
    for m in range(1,9):
        t=17-m
        for c in range(1,26):
            for k in range(1,26-c*t):
                l,r=divmod(c*c*m*t,k)
                if r or l+c*m>25 or k*m%2 or l*t%2:
                    continue
                assert c==1
                cases.append((m,k,t,l,max(k+t,l+m)))
    assert len(cases)==17
    def side(m,k,s,weak=0):
        if k<m and (m!=11 or 10%k==0 or weak==1):
            return True
        q,r=divmod(m*k,s)
        return not r and any(m%u==0 and q<=2*u*u and (not q%u or weak==2)
                             for u in range(1,m+1) if u<=q)
    def misses(weak):
        for m,k,t,l,d in cases:
            for s in range(2 if weak==3 else 3,max(m*k,t*l)+1):
                if not (side(m,k,s,weak) and side(t,l,s,weak)):
                    continue
                if s%3==0 and d>=18 or (s%4==0 or s%5==0) and d>=20 or s%7==0 and d>=24:
                    continue
                yield m,k,t,l,d,s
    assert not list(misses(0))
    for w in (1,2,3):
        counterexample = next(misses(w))
        assert counterexample == {1:(6,11,11,6,22,11),2:(5,6,12,10,18,5),
                                  3:(1,2,16,8,18,2)}[w]
    for a,d in ((19,18),(41,20),(239,24),(443,26),(5459,None)):
        assert gcd(a,5460)==1
        assert next((e for q,e in ((3,18),(4,20),(5,20),(7,24),(13,26))
                     if a%q==1),None)==d
    return cases


def label_candidates():
    def possible(m,r):
        h = m-r-1
        return (0<r and (r==1 or (r<m and (not h or r<=h*(h-1))))
                and (m!=11 or 10%r==0) and (m!=16 or r not in (4,8)))
    out=[]
    for m in range(1,17):
        t = 17-m
        for k in range(m,m+9):
            l, rem = divmod(m*t,k)
            if rem or m*k%2 or t*l%2:
                continue
            for r,s in product(range(1,m+1),range(1,t+1)):
                if not possible(m,r) or k%r or not possible(t,s) or l%s:
                    continue
                a,b=k//r,l//s
                w,d=lcm(a,b),k+t
                if (w%3==0 and d>=18 or (w%4==0 or w%5==0) and d>=20 or
                    w%7==0 and d>=24 or w%13==0 and d>=26):
                    continue
                out.append((m,t,k,l,r,s,a,b))
    assert out == [(1,16,2,8,1,1,2,8),(1,16,2,8,1,2,2,4)]
    return out


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for name,graph,degrees in [
        ('fifty-one',exceptional(),{10,24}), ('prime',four(5),{5,20}),
        ('square',four(9,3),{5,20}), ('product',four(15,3),{5,20})]:
        info=graph.audit()
        assert {d for d,_ in info['degrees']}==degrees
        print(name,json.dumps(info),flush=True)
    for n,k,degrees in [(7,3,{16,18}),(43,3,{16,18}),(11,5,{8,20}),
                        (239,7,{16,24}),(443,13,{8,26})]:
        graph=oriented(n,k)
        info=graph.audit()
        assert {d for d,_ in info['degrees']}==degrees
        if n<=11:
            assert rank(([int(j in r) for j in graph.vertices] for r in graph.rows),1009)==17*n-1
        bad=oriented(n,k,True)
        assert bad.rows == graph.rows
        flip=bad.moves[4]
        assert sorted(flip) == list(graph.vertices)
        start=graph.m*n
        assert any(flip[j] not in bad.rows[flip[start]] for j in bad.rows[start])
        print(f'order-{k}-steps at {n}',json.dumps(info),flush=True)
    sep=separation().audit(marked=False)
    assert sep['vertex_orbits']==[544,2295] and sep['degrees']==[(256,2295),(360,544)]
    print('order-2839',json.dumps(sep))
    table = small_table()
    assert table['raw']==31
    print('divisibility',json.dumps(table))
    print('cell minima',json.dumps(label_candidates()))
    print('degree cases',json.dumps(arith()))
    print(negative_checks())


if __name__ == '__main__':
    main()
