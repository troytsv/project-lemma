"""Direct graph certificate, Python 3 standard library. Run with assertions on."""
from array import array
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from time import process_time
from math import comb, prod, gcd, isqrt
from pathlib import Path
import re, sys

HERE = Path(__file__).resolve().parents[1]/'formal'


def generators(n):
    # A cycle and an adjacent transposition generate the symmetric group.
    if n > 1:
        yield tuple(range(1, n)) + (0,)
    if n > 2:
        yield (1, 0, *range(2, n))


def lift(labels, fun):
    index = {x: i for i, x in enumerate(labels)}
    return tuple(index[fun(x)] for x in labels)


def transform(pair, perm):
    return tuple(sorted(perm[x] for x in pair))


def label_graph(case):
    if case == 'disjoint':
        return (5,1,list(range(3)),lambda a,b:a!=b,list(generators(3)),2)
    if case == 'pilot':
        return (7, 2, list(range(5)), lambda a,b: (a-b)%5 in (1,4),
                [tuple(range(1,5))+(0,), (0,4,3,2,1)], 1)
    if case == 'false':
        # Nine disjoint complete multipartite graphs with five classes of size three.
        labels = list(product(range(9), range(5), range(3)))
        perms = [lift(labels, lambda a: a[:j]+(p[a[j]],)+a[j+1:])
                 for j,n in enumerate((9,5,3)) for p in generators(n)]
        # Moving all triples together would preserve equality of the last label.
        perms.extend(lift(labels, lambda a: (a[0],a[1],p[a[2]]) if a[1]==0 else a)
                     for p in generators(3))
        return (17,4,labels,lambda a,b: a[0]==b[0] and a[1]!=b[1],perms,3)
    assert case == 'target'
    labels = list(product(range(3),range(3),combinations(range(6),2)))
    perms = [lift(labels,lambda a: (p[a[0]],a[1],a[2])) for p in generators(3)]
    perms.extend(lift(labels,lambda a: (a[0],p[a[1]],a[2])) for p in generators(3))
    perms.extend(lift(labels,lambda a: (a[0],a[1],transform(a[2],p))) for p in generators(6))
    def adjacent(a,b):
        return a[0]==b[0] and a[1]!=b[1] and all(x not in b[2] for x in a[2])
    return 17,4,labels,adjacent,perms,3


def build(case):
    v,t,labels,adj,label_perms,weight = label_graph(case)
    m = len(labels)
    pairs = list(combinations(range(v),2))
    first = [(i,j) for i in range(v) for j in range(m)]
    second = list(product(pairs,range(t)))
    split = len(first)
    n = split + len(second)
    rows = [bytearray(n) for _ in range(n)]
    edges = array('I')
    def add(x,y):
        assert x < y and not rows[x][y]
        rows[x][y] = rows[y][x] = 1
        edges.append(x*n+y)
    allowed = [[b for b,y in enumerate(labels) if adj(x,y)] for x in labels]
    assert all(a not in row and all(a in allowed[b] for b in row)
               for a,row in enumerate(allowed))
    for x,(i,a) in enumerate(first):
        for j in range(i+1,v):
            for b in allowed[a]:
                add(x,j*m+b)
        for y,(e,b) in enumerate(second,split):
            if i in e:
                add(x,y)
    overlap = 0 if case=='disjoint' else 1
    for x,(e,a) in enumerate(second,split):
        for y,(f,b) in enumerate(second,split):
            if x < y and (t==1 or a!=b) and len(set(e)&set(f))==overlap:
                add(x,y)
    perms = []
    for p in generators(v):
        left = lift(first,lambda x:(p[x[0]],x[1]))
        right = lift(second,lambda x:(transform(x[0],p),x[1]))
        perms.append(left+tuple(split+i for i in right))
    for p in label_perms:
        perms.append(lift(first,lambda x:(x[0],p[x[1]]))+tuple(range(split,n)))
    for p in generators(t):
        right = lift(second,lambda x:(x[0],p[x[1]]))
        perms.append(tuple(range(split))+tuple(split+i for i in right))
    return rows,edges,split,weight,perms


def orbit_sizes(points,capacity,actions):
    seen = bytearray(capacity)
    sizes = []
    for start in points:
        if seen[start]:
            continue
        seen[start] = 1
        q = array('I',[start])
        for x in q:
            for y in actions(x):
                if not seen[y]:
                    q.append(y)
                    seen[y] = 1
        sizes.append(len(q))
    return sorted(sizes)


def check_graph(rows,edges,split,weight,perms):
    n = len(rows)
    assert sum(sum(r) for r in rows)==2*len(edges)
    for p in perms:
        assert sorted(p)==list(range(n))
    # A permutation preserving all edges is an automorphism of a finite simple graph.
    def edge_images(z):
        x,y = divmod(z,n)
        for p in perms:
            i,j = p[x],p[y]
            assert rows[i][j]
            yield i*n+j if i<j else j*n+i
    vo = orbit_sizes(range(n),n,lambda x: (p[x] for p in perms))
    eo = orbit_sizes(edges,n*n,edge_images)
    degs = list(map(sum,rows))
    degrees = Counter(degs)
    assert len(degrees)==len(vo)==2 and sorted(degrees.values())==vo
    edge_types = Counter(tuple(sorted((degs[x],degs[y])))
                         for x,y in (divmod(z,n) for z in edges))
    assert len(edge_types)==len(eo)==3 and sorted(edge_types.values())==eo
    # Check the actual rows, with point value -1 and pair value weight.
    assert all(sum(r[:split])==weight*sum(r[split:]) for r in rows)
    print(n,len(edges),dict(degrees),vo,eo,sha256(b''.join(rows)).hexdigest(),flush=True)


def rank31(rows):
    # One 16-bit lane per entry, low lane first. Each stored value <= 1054.
    # row + c*pivot <= 31*1054 < 32768, no carries across lanes.
    # Reduce by adding the low 10 bits to the rest since 1024 = 1 (mod 31).
    # This restores the bound 1023+31. No assumption of nonzero leading minors.
    assert all(len(row)==len(rows[0]) and min(row)>=0 and max(row)<=1054 for row in rows)
    m = [int.from_bytes(array('H',list(r)),'little') for r in rows]
    assert sys.byteorder=='little' and array('H').itemsize==2
    low = int.from_bytes(b'\xff\x03'*len(rows[0]),'little')
    high = int.from_bytes(b'\x1f\x00'*len(rows[0]),'little')
    rank = 0
    for _ in range(len(rows[0])):
        for i in range(rank,len(m)):
            if (m[i]&65535)%31:
                m[rank],m[i] = m[i],m[rank]
                h = pow(m[rank]&65535,-1,31)
                b = m[rank]>>16
                multiples = tuple(((-j*h)%31)*b for j in range(31))
                rank += 1
                break
        else:
            multiples = (0,)*31
        low >>= 16
        high >>= 16
        for i in range(rank,len(m)):
            w = m[i]
            k = (w&65535)%31
            if k:
                z = (w>>16)+multiples[k]
                m[i] = (z&low)+((z>>10)&high)
            else:
                m[i] = w>>16
    return rank


def scalar_rank(rows,p):
    a = [list(r) for r in rows]
    i = 0
    for j in range(len(a[0])):
        pivot = next((k for k in range(i,len(a)) if a[k][j]%p),None)
        if pivot is None:
            continue
        a[i],a[pivot] = a[pivot],a[i]
        for k in range(i+1,len(a)):
            a[k] = [(x*a[i][j]-y*a[k][j])%p for x,y in zip(a[k],a[i])]
        i += 1
    return i


def target_symmetry(rows,split):
    # Recover all unordered pair indices from the actual mixed columns.
    cols = Counter(bytes(r[:split]) for r in rows[split:])
    pts = Counter(bytes(r[split:]) for r in rows[:split])
    assert len(pts)==17 and set(pts.values())=={135}
    assert len(cols)==136 and set(cols.values())=={4}
    fibres = [[] for _ in range(17)]
    ids = {s:i for i,s in enumerate(pts)}
    for j,r in enumerate(rows[:split]):
        fibres[ids[bytes(r[split:])]].append(j)
    ends = [tuple(i for i,f in enumerate(fibres) if c[f[0]]) for c in cols]
    assert sorted(ends)==list(combinations(range(17),2))
    # Extract a point-label matrix at two different points. The common-neighbour
    # relation with multiplicity two recovers the nine colours.
    def parts(adjacency):
        left = set(range(len(adjacency)))
        answer = []
        while left:
            q = [left.pop()]
            for x in q:
                seen = adjacency[x]&left
                q.extend(seen)
                left -= seen
            answer.append(set(q))
        return answer
    neighbors = [{i for i,y in enumerate(fibres[1]) if rows[x][y]} for x in fibres[0]]
    assert sorted(map(len,parts(neighbors)))==[45]*3
    two = [{i for i,v in enumerate(neighbors) if len(u&v)==2} for u in neighbors]
    colors = parts(two)
    assert sorted(map(len,colors))==[15]*9
    for c in colors:
        stars = [set(A) for A in combinations(c,5) if all(not two[x].intersection(A) for x in A)]
        assert len(stars)==6 and all(len(u&v)==1 for u,v in combinations(stars,2))
        assert len({next(iter(u&v)) for u,v in combinations(stars,2)})==15
    print('from target adjacency: 17 points, 136 pairs, 3 components, 9 colours, 6 stars per colour')


def verify(case):
    assert __debug__
    start = process_time()
    rows,edges,split,weight,perms = build(case)
    check_graph(rows,edges,split,weight,perms)
    if case in ('target','false'):
        assert len(rows)==2839 and len(edges)==391680 and split==2295
        assert Counter(map(sum,rows))=={256:2295,360:544}
        assert Counter((z//len(rows)>=split)+(z%len(rows)>=split) for z in edges)=={0:220320,1:146880,2:24480}
    if case=='target':
        target_symmetry(rows,split)
        assert sha256(b''.join(rows)).hexdigest()=='19cecae14758b969af1e52f04969372d3a48372d48d62900f975133e2eba3e5e'
        assert all(sum(r[:split])!=2*sum(r[split:]) for r in rows)
    if case=='false':
        # The difference of the first two unit vectors is a second real null vector.
        assert rows[0]==rows[1]
        print("rejected twin columns",0,1)
    else:
        r = rank31(rows)
        if case in ('disjoint','pilot'):
            assert r==scalar_rank(rows,31)
        if case=='pilot':
            assert scalar_rank(rows,5)==75  # additional modular kernel
        print("rank mod 31",r)
        assert r==len(rows)-1
    print(case,"CPU seconds",round(process_time()-start,3))


def equal_halves(v,rule,t,control=False):
    # Both sides have the same label set (point, pair, digit). Identify them
    # literally so a mistaken side swap is easy to test.
    L = list(combinations(range(v),2))
    W = list(product(range(v),L,range(t)))
    def related(p,q):
        return len(set(p)&set(q))==int(rule=='meet')
    def edge(x,y):
        i,p,a = x
        j,q,b = y
        return i!=j and related(p,q) and (t==1 or a!=b)
    n = len(W)
    G = [bytearray(edge(x,y) for y in W) for x in W]
    rows = [G[i]+bytearray(x[0] in y[1] for y in W) for i,x in enumerate(W)]
    rows += [bytearray(x[0] in y[1] for x in W)+G[j] for j,y in enumerate(W)]
    assert all(sum(row)==v*(v-1)*2*t and sum(row[:n])==sum(row[n:]) for row in rows)
    assert all(rows[i][j]==rows[j][i] for i,j in product(range(2*n),repeat=2))
    assert (len(set(bytes(r[n:]) for r in rows[:n])),len(set(bytes(r[:n]) for r in rows[n:])))==(v,len(L))
    assert any(rows[i][j+n]!=rows[i+n][j] for i,j in product(range(n),repeat=2))
    # Separate permutations for the three kinds of coordinates. Check the
    # full graphs and all undirected edges using generators on both halves.
    perms = []
    for g in generators(v):
        perms.append(lift(W,lambda x:(g[x[0]],x[1],x[2]))+
                     tuple(n+i for i in lift(W,lambda x:(x[0],transform(x[1],g),x[2]))))
        perms.append(lift(W,lambda x:(x[0],transform(x[1],g),x[2]))+tuple(range(n,2*n)))
        perms.append(tuple(range(n))+tuple(n+i for i in lift(W,lambda x:(g[x[0]],x[1],x[2]))))
    for g in generators(t):
        z = lift(W,lambda x:(x[0],x[1],g[x[2]]))
        perms.append(z+tuple(range(n,2*n)))
        perms.append(tuple(range(n))+tuple(n+i for i in z))
    assert all(sorted(p)==list(range(2*n)) for p in perms)
    assert orbit_sizes(range(2*n),2*n,lambda i:(p[i] for p in perms))==[n,n]
    def images(z):
        i,j = divmod(z,2*n)
        for p in perms:
            x,y = p[i],p[j]
            assert rows[x][y]
            yield 2*n*min(x,y)+max(x,y)
    edges = (i*2*n+j for i,j in combinations(range(2*n),2) if rows[i][j])
    k = v*(v-1)*t
    assert orbit_sizes(edges,4*n*n,images)==[n*k//2,n*k//2,n*k]
    rank = rank31(rows)
    if control:
        # Two complementary pairs in the four-set have the same meet neighbours.
        assert (v,rule,t)==(4,'meet',1)
        z = [int(i==0)*((p==(0,1))-(p==(2,3))) for i,p,a in W]+[0]*n
        assert any(z) and all(sum(x*y for x,y in zip(row,z))==0 for row in rows)
        assert rank<2*n-1
    else:
        assert rank==2*n-1
    print('isomorphic halves',v,rule,t,'order',2*n,'degree',sum(rows[0]),'rank mod 31',rank,
          'negative control' if control else 'accepted')


def sharp():
    W = list(combinations(range(4),2))
    left = range(4)
    right = list(product(W,range(2)))
    rows = [[int(i!=j) for j in left]+[int(i in p) for p,b in right] for i in left]
    rows += [[int(i in p) for i in left]+[int(a!=b and len(set(p)&set(q))==1) for q,b in right]
             for p,a in right]
    assert list(map(sum,rows))==[9]*4+[6]*12
    x = [-2]*4+[1]*12
    z = [0]*4+[((p==(0,1))-(p==(2,3)))*(-1)**a for p,a in right]
    assert any(z) and all(sum(i*j for i,j in zip(r,f))==0 for f in (x,z) for r in rows)
    r = scalar_rank(rows,31)
    assert r==rank31(rows) and r<15
    print('sharp 16 vertex failure, independent exact null vectors and rank',r,'mod 31')


def quadrangle():
    # Generate isotropic planes as RREF row spaces and forms by their restrictions
    # to two basis vectors. No Lean seed data is used in constructing the geometry.
    F = range(4)
    mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    def add(x,y):
        return tuple(a^b for a,b in zip(x,y))
    def scale(c,x):
        return tuple(mul[c][a] for a in x)
    def polar(x,y):
        return mul[x[0]][y[2]] ^ mul[x[1]][y[3]] ^ mul[x[2]][y[0]] ^ mul[x[3]][y[1]]
    def norm(x):
        return mul[x[0]][x[2]] ^ mul[x[1]][x[3]]
    def q(w,x):
        c = polar(w,x)
        return norm(x) ^ mul[c][c]
    V = list(product(F,repeat=4))
    H = [w for w in V if norm(w) == mul[norm(w)][norm(w)]]
    planes = {}
    for i,j in combinations(F,2):
        free = [(r,k) for r,p in enumerate((i,j)) for k in F if k>p and k!=j]
        for assignment in product(F,repeat=len(free)):
            basis = [[int(k==t) for k in F] for t in (i,j)]
            for (r,k),val in zip(free,assignment):
                basis[r][k] = val
            x,y = map(tuple,basis)
            if not polar(x,y):
                plane = tuple(sorted(add(scale(c,x),scale(d,y)) for c,d in product(F,repeat=2)))
                assert plane not in planes and len(set(plane))==16
                planes[plane] = x,y
    L = sorted(planes)
    assert len(L)==85 and len(H)==136
    U,J = range(85),range(136)
    C = [{j for j,w in enumerate(H) if all(q(w,x)==0 for x in planes[l])} for l in L]
    T = [{i for i in U if j in C[i]} for j in J]
    A = [{i for i,u in enumerate(L) if l!=u and len(set(l)&set(u))==4} for l in L]
    B = [{j for j,u in enumerate(H) if w!=u and q(w,add(u,w))==0} for w in H]
    for rel,size in [(A,20),(B,75),(C,16),(T,10)]:
        assert all(len(row)==size for row in rel)
    for i,j in product(U,repeat=2):
        assert len(C[i]&C[j])==1+15*(i==j)+3*(j in A[i])
    for i,j in product(J,repeat=2):
        assert len(T[i]&T[j])==10*(i==j)+2*(j in B[i])
    for i,j in product(U,J):
        assert len(A[i]&T[j])==2+3*(j in C[i])
        assert (j in C[i])==all(q(H[j],x)==0 for x in L[i])
    literal = (HERE/'QuadData.lean').read_text(encoding='utf8')
    mask = int(re.search(r'def cells : ℕ := (0x[0-9a-f]+)',literal).group(1),16)
    assert mask==sum(1<<(i*136+j) for i in U for j in C[i])
    assert (mask^1).bit_count()!=1360
    # Check the five compact maps against geometric formulae. Also use
    # a separate list of six transvections to navigate the three arc sets.
    def transvection(z):
        def line(x):
            return add(x,scale(polar(z,x),z))
        def form(w):
            d = 1 ^ norm(z)
            return add(line(w),scale(mul[d][d],z))
        return line,form
    def perm(action):
        f,g = action
        u = lift(L,lambda l:tuple(sorted(map(f,l))))
        v = lift(H,g)
        assert sorted(u)==list(U) and sorted(v)==list(J)
        assert all({v[j] for j in C[i]}==C[u[i]] for i in U)
        return u,v
    def shear(a):
        return lambda x:(x[0]^mul[a][x[1]],x[1],x[2],x[3]^mul[a][x[2]])
    basic = [lambda x:(x[1],x[0],x[3],x[2]),shear(1),shear(2)]
    lean = [perm((f,f)) for f in basic]+[perm(transvection(z)) for z in [(0,0,1,0),(1,0,1,0)]]
    packed = [int(x,16) for x in re.findall(r'^\| [0-4] => (0x[0-9a-f]+)',literal,re.M)]
    assert packed==[int.from_bytes(bytes(z),'little') for side in zip(*lean) for z in side]
    assert C[0]==set(range(16)) and L[0]==tuple((0,0,i,j) for i,j in product(F,repeat=2))
    searches = (
        ('goL', 0, None, (0,)), ('goR', 1, None, (0,)),
        ('fixLL', 0, 0, (0,1,21)), ('fixLR', 1, 0, (0,16)), ('fixRR', 1, 1, (0,1,17)))
    for pos,(name,side,fix,roots) in enumerate(searches):
        maps = {i:g[side] for i,g in enumerate(lean) if fix is None or g[fix][0]==0}
        assert all(p[p[i]]==i for p in maps.values() for i in range(len(p)))
        size = len(lean[0][side])
        dist,rule,base = [0]*size,[0]*size,{}
        for root in range(size):
            if root in base:
                continue
            base[root] = root
            queue = [root]
            for i in queue:
                for a,g in maps.items():
                    j = g[i]
                    if j not in base:
                        queue.append(j)
                        dist[j],rule[j],base[j] = dist[i]+1,a,root
        assert tuple(sorted(set(base.values())))==roots
        m = re.search(r'def '+name+r'\s+: ℕ × ℕ := \((0x[0-9a-f]+),\s*(0x[0-9a-f]+)\)',literal)
        costs,steps = [int(x,16).to_bytes(size,'little') for x in m.groups()]
        expected = ((85,),(136,),(1,20,64),(16,120),(1,75,60))[pos]
        assert max(dist)==(9,9,10,10,9)[pos]
        assert tuple(Counter(base.values())[r] for r in roots)==expected
        print(name,'maps',tuple(maps),'orbit sizes',expected,'maximum distance',max(dist))
        assert bytes(dist)==costs and bytes(rule)==steps
        assert all(steps[i] in maps and costs[maps[steps[i]][i]]+1==costs[i]
                   for i in range(size) if i not in roots)
    generators = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,0,0),(2,0,0,0)]
    more = [perm(transvection(z)) for z in generators]
    def arcs(rel,actions):
        seen = [(0,min(rel[0]))]
        visited = set(seen)
        for i,j in seen:
            for f,g in actions:
                x,y = f[i],g[j]
                assert y in rel[x]
                if (x,y) not in visited:
                    visited.add((x,y))
                    seen.append((x,y))
        assert len(seen)==sum(map(len,rel))
        return len(seen)
    for ps in (lean,more):
        counts = arcs(A,[(f,f) for f,g in ps]),arcs(B,[(g,g) for f,g in ps]),arcs(C,ps)
        assert counts==(1700,10200,1360)
    # Materialize two typical *full* rows. Orient the operations on the
    # labelled vertices independently of the block-rank calculation.
    X = list(product(range(15),range(5),range(13)))
    Y = list(product(range(2),range(14)))
    left = [(j,x) for j in U for x in X]
    right = [(j,y) for j in J for y in Y]
    v = (14,4,12)
    w = (1,13)
    xrow = [(i in A[84] and a!=v[0] and b!=v[1] and (z-v[2])%13 in (1,5,8,12)) for i,(a,b,z) in left]
    xrow += [j in C[84] for j,_ in right]
    yrow = [i in T[135] for i,_ in left]
    yrow += [(j in B[135] and c==w[0] and d!=w[1]) for j,(c,d) in right]
    assert len(xrow)==len(yrow)==86683 and sum(xrow)==4928 and sum(yrow)==10725
    assert all(sum(a[:len(left)])==10*sum(a[len(left):]) for a in (xrow,yrow))
    # These are the integral rows on fibre-constant vectors, before taking any
    # eigenspace decomposition. Check rank also by ordinary scalar elimination.
    rows = [[224*(j in A[i]) for j in U]+[28*(j in C[i]) for j in J] for i in U]
    rows += [[975*(i in T[j]) for i in U]+[13*(i in B[j]) for i in J] for j in J]
    assert all(sum(r[:85])==10*sum(r[85:]) for r in rows)
    assert rank31(rows)==scalar_rank(rows,31)==220
    # Drop a flag and its transpose. The claimed vector must stop working.
    k = min(C[0])
    rows[0][85+k] = rows[85+k][0] = 0
    assert sum(sum(r[:85])!=10*sum(r[85:]) for r in rows)==2
    print('86683 geometry 85 x 136 and 5 maps exact, 2 generator systems, arcs',
          counts,'quotient rank 220 mod 31, deleted flag rejected')


def paired(v,w,m,n,p,d):
    # 125 = 5^3, X^3+X+1 has no root in F_5.
    def mul(x,y):
        if v!=125:return x*y%v
        ax,bx,cx=x%5,x//5%5,x//25
        ay,by,cy=y%5,y//5%5,y//25
        a=ax*ay;b=ax*by+bx*ay;c=ax*cy+bx*by+cx*ay;f=bx*cy+cx*by;g=cx*cy
        return (a-f)%5+5*((b-f-g)%5)+25*((c-g)%5)
    def power(x,r):
        if v!=125:return pow(x,r,v)
        y=1
        for i in range(r):y=mul(x,y)
        return y
    neg=4 if v==125 else v-1
    if v==125:
        assert all((b**3+b+1)%5 for b in range(5))
    X = {x:power(x,m) for x in range(1,v)}
    Y = {y:pow(y,n,w) for y in range(1,w)}
    T=[(x,y) for x in X for y in Y
       if (X[x],Y[y]) in ((1,1),(neg,w-1))]
    assert len(T)==2*m*n
    M=[(1,1)]
    for i in range(d):M.append((mul(M[-1][0],p%(neg+1)),M[-1][1]*p%w))
    def rays(l):
        S=Counter()
        for a,b in M[:l]:
            S.update((mul(a,x),b*y%w) for x,y in T)
        return (len(S),max(S.values()))
    short,correct,long = map(rays,(d-1,d,d+1))
    assert correct==((v-1)*(w-1),1)
    assert short==((d-1)*len(T),1) and long==((v-1)*(w-1),2)
    assert (v-1)*(w-1)%p
    print('shift set',v,w,len(T),'distinct and max multiplicity for d-1,d,d+1',short,correct,long)
    if v==619:
        # The multiplicities here come from the actual steps, not the balance equation.
        freq = Counter(x for x,y in T)
        assert freq==Counter({i:3 for i in range(1,v)})
        assert {y for x,y in T if x==1}.isdisjoint({y for x,y in T if x==618})
        assert len({y for x,y in T})==6
        assert gcd(619*103,119467)==619 and 619*103*len(T)%4==2
        # One full row of each type in the labelled graph.
        xy = set(T)
        right = list(product(range(v),range(15),range(6)))
        left = list(product(range(v),range(w)))
        lrow = [((i-618)%v,(a-102)%w) in xy for i,a in left]+[i==618 for i,_,_ in right]
        rrow = [i==618 for i,_ in left]+[i==618 and b==14 and c!=5 for i,b,c in right]
        assert len(lrow)==len(rrow)==119467 and sum(lrow)==1944 and sum(rrow)==108
        assert all(5*sum(r[:len(left)])==103*sum(r[len(left):]) for r in (lrow,rrow))
        rows = [[freq[(j-i)%v] for j in range(v)]+[90*(i==j) for j in range(v)] for i in range(v)]
        rows += [[103*(i==j) for j in range(v)]+[5*(i==j) for j in range(v)] for i in range(v)]
        assert all(5*sum(r[:v])==103*sum(r[v:]) for r in rows)
        assert rank31(rows)==2*v-1
        print('119467 column quotient rank 1237 mod 31')


def binary_lines():
    lines = sorted({tuple(sorted([i,j,i^j])) for i,j in combinations(range(1,32),2)})
    matrix = [bytearray(set(x).isdisjoint(y) for y in lines) for x in lines]
    assert len(lines)==155 and all(sum(row)==112 for row in matrix)
    assert rank31(matrix)==scalar_rank(matrix,31)==155
    actions = (lambda x:((x<<1)&31)+(x>>4), lambda x:(x&28)|((x&1)<<1)|((x&2)>>1),
               lambda x:x^((x&1)<<1))
    gs = [lift(lines,lambda l:tuple(sorted(map(g,l)))) for g in actions]
    assert all(sorted(g)==list(range(155)) for g in gs)
    def step(z):
        i,j = divmod(z,155)
        for g in gs:
            assert matrix[g[i]][g[j]]
            yield g[i]*155+g[j]
    arcs = [i*155+j for i,j in product(range(155),repeat=2) if matrix[i][j]]
    assert orbit_sizes(arcs,155**2,step)==[17360]
    print('binary lines rank 155 mod 31, one orbit on 17360 arcs')


def signs():
    for h in range(1,5):
        k = 2**h
        q = [int(bool(z&3)) ^ (sum(((z>>j)&3)==3 for j in range(2,2*h,2))%2)
             for z in range(k*k)]
        M = [bytearray(q[x^y] for y in range(len(q))) for x in range(len(q))]
        assert all(sum(row)==k*(k+1)//2 for row in M)
        assert rank31(M)==k*k
        assert all(any(q[w] and q[x^w] and q[y^w] for w in range(len(q)))
                   for x,y in product(range(len(q)),repeat=2) if q[x] and q[y])
    print('binary affine forms h=1..4, signs, degree, common neighbours and mod 31 rank')


def polar(h, size, degree):
    q = [int(bool(z&3)) ^ (sum(((z >> (2*i))&3)==3 for i in range(1,h))%2)
         for z in range(4**h)]
    labels = [z for z in range(1,len(q)) if not q[z]]
    assert len(labels)==size
    matrix = [bytearray(x!=y and not q[x^y] for y in labels) for x in labels]
    assert all(sum(r)==degree for r in matrix)
    assert rank31(matrix)==size
    moves = [lift(labels,lambda x:x if q[x^z] else x^z) for z in range(len(q)) if q[z]]
    assert all(sorted(g)==list(range(size)) for g in moves)
    arcs = [x*size+y for x,y in product(range(size),repeat=2) if matrix[x][y]]
    def images(index):
        x,y=divmod(index,size)
        for g in moves:
            assert matrix[g[x]][g[y]]
            yield g[x]*size+g[y]
    assert orbit_sizes(arcs,size**2,images)==[size*degree]
    print("orthogonal",h,size,degree, "full mod 31", "one orbit on",len(arcs),"arcs")


def label(spec):
    fixed = {'O27':(27,10),'O119':(119,54),'T91':(91,18),'T3875':(3875,310),
             'P13':(13,6),'P25':(25,12),'P31':(31,10),'P43':(43,6),'J7.3.2':(35,18),
             'V16':(16,10),'V64':(64,36),'L155':(155,112),'U13':(13,4)}
    def one(f):
        if f in fixed:
            return fixed[f]
        n,*rest = map(int,f[1:].split('.'))
        if f[0]=='D':
            k, = rest
            assert n>=2*k
            return comb(n,k),comb(n-k,k)
        assert n>0 and not rest
        if f[0]=='I':return n,1
        if f[0]=='K' and n>=2:return n,n-1
        if f[0]=='C' and n%2 and n>=3:return n,2
        if f[0]=='J' and n>=5:return comb(n,2),2*(n-2)
        raise ValueError(f)
    sizes,degrees = zip(*(one(f) for f in spec.split('*')))
    return prod(sizes),prod(degrees)


def small_cases():
    rows,edges,split,weight,perms = build('disjoint')
    assert (len(rows),split,weight)==(25,15,2)
    # Figure 1 uses points in lexicographic order, then pairs in that order.
    pairs = list(combinations(range(5),2))
    neighbors = lambda i: {j for j,x in enumerate(rows[i]) if x}
    assert neighbors(0)=={3*i+a for i in range(1,5) for a in (1,2)}|{15,16,17,18}
    assert neighbors(15)==set(range(6))|{15+pairs.index(e) for e in [(2,3),(2,4),(3,4)]}
    assert list(map(sum,rows))==[12]*15+[9]*10
    # Change only the pair rule to meet. This preserves the two sides and
    # the generating action but violates 2mt=Drs and produces full rank.
    for i,p in enumerate(pairs,15):
        for j,q in enumerate(pairs,15):
            rows[i][j] = len(set(p)&set(q))==1
    assert list(map(sum,rows))==[12]*15+[12]*10
    assert sum(sum(r[:15])!=2*sum(r[15:]) for r in rows)==10
    assert rank31(rows)==scalar_rank(rows,31)==25
    print('25 Figure 1 lists exact, meet instead of disjoint has rank 25 mod 31')

    # The previously published 35-vertex instance, reconstructed independently.
    labels = list(product(pairs,range(3)))
    adj = [bytearray([i!=j for j in range(5)]+[i in p for p,a in labels])
           for i in range(5)]
    adj += [bytearray([i in p for i in range(5)]+
                      [a!=b and set(p).isdisjoint(q) for q,b in labels])
            for p,a in labels]
    assert list(map(sum,adj))==[16]*5+[8]*30
    assert all(3*sum(r[:5])==sum(r[5:]) for r in adj)
    assert rank31(adj)==scalar_rank(adj,31)==34
    key = sha256(b''.join(adj)).hexdigest()
    assert key=='311754c1847eb69298db6d6a8c43af8de664d19ac5204676c4020d76c32c38d8'
    print('35 graph from labels, 160 edges, rank 34 mod 31',key)


def journal_figure(pdf):
    """Optional comparison to the printed Figure 3, not an input to a theorem."""
    import zlib
    from math import dist
    raw = pdf.read_bytes()
    assert sha256(raw).hexdigest()=='a0fcc78fd2de90fe417e8c517f8373b1e9a12a5a5e22f53551fbc923e69075b5'
    # The exact file uses object 109 on printed p. 815. Isolate the first figure.
    stream = raw.split(b'\n109 0 obj\n',1)[1].split(b'\nstream\n',1)[1]
    data = zlib.decompress(stream).decode('ascii').split('0.399902',1)[1].split('BT',1)[0]
    # The filled circles give their centres after the closing path. Use only
    # the start and end of each edge, ignoring Bezier control points.
    pos = [tuple(map(float,p)) for p in re.findall(r'^h\n(\S+) (\S+) m\nf$',data,re.M)]
    paths = re.findall(r'^(\S+) (\S+) m\n([0-9. ]+) [lc]\nS$',data,re.M)
    assert len(pos)==35 and len(paths)==160
    def endpoint(words):
        z = tuple(map(float,words))
        (a,i),(b,j) = sorted((dist(z,p),i) for i,p in enumerate(pos))[:2]
        assert a<42 and b>53 and b-a>20  # tenths of a point
        return i
    E = {tuple(sorted((endpoint((x,y)),endpoint(t.split()[-2:])))) for x,y,t in paths}
    assert len(E)==160 and all(i<j for i,j in E)
    adj = [{j for j in range(35) if (min(i,j),max(i,j)) in E} for i in range(35)]
    X = [i for i,a in enumerate(adj) if len(a)==16]
    Y = [i for i,a in enumerate(adj) if len(a)==8]
    assert len(X)==5 and len(Y)==30
    pair = {i:tuple(j for j,x in enumerate(X) if x in adj[i]) for i in Y}
    pairs = list(combinations(range(5),2))
    assert Counter(pair.values())=={p:3 for p in pairs}
    # A missing edge between disjoint pairs forces equal colour. Recover the
    # three colour classes by following just these missing edges.
    colors = {}
    for i in Y:
        if i in colors:continue
        c = len(set(colors.values()))
        colors[i] = c
        todo = [i]
        for j in todo:
            for k in Y:
                if set(pair[j]).isdisjoint(pair[k]) and k not in adj[j]:
                    if k not in colors:
                        colors[k] = c
                        todo.append(k)
                    assert colors[k]==c
        assert len(todo)==10
    labels = list(product(pairs,range(3)))
    index = {(pair[i],colors[i]):i for i in Y}
    order = X+[index[z] for z in labels]
    assert sorted(order)==list(range(35))
    def rule(i,j):
        if i>j:return rule(j,i)
        if j<5:return i!=j
        if i<5:return i in labels[j-5][0]
        (p,u),(q,v) = labels[i-5],labels[j-5]
        return u!=v and set(p).isdisjoint(q)
    rows = [bytearray(j in adj[i] for j in order) for i in order]
    assert all(rows[i][j]==rule(i,j) for i,j in product(range(35),repeat=2))
    assert all(3*sum(r[:5])==sum(r[5:]) for r in rows)
    assert rank31(rows)==scalar_rank(rows,31)==34
    key = sha256(b''.join(rows)).hexdigest()
    assert key=='311754c1847eb69298db6d6a8c43af8de664d19ac5204676c4020d76c32c38d8'
    print('journal Figure 3, 35 vertices, 160 edges, 1225 entries, rank 34 mod 31',key)
    def counts(ps):
        return {len(set(ps[i]).intersection(ps[j])) for i,j in E if i in Y and j in Y}
    swap = {(0,1):(0,2),(0,2):(0,1)}
    changed = {i:swap.get(p,p) for i,p in pair.items()}
    assert counts(pair)=={0} and counts(changed)=={0,1}
    assert Counter(changed.values())==Counter(pair.values())
    print('same degrees after swapping two pair assignments, right edges now have 0 or 1 common point')


def catalogue():
    def read(file):
        return (HERE/file).read_text(encoding="utf8")
    def parse(source,name):
        expr = r"def "+name+r" : List ℕ := \[(.*?)\]"
        return [int(n) for n in re.search(expr,source).group(1).split(',')]
    conclusion = read('Conclusion.lean')
    table = parse(conclusion,'table5')
    prior = parse(read('Problem006.lean'),
                  'publishedOrders')
    assert len(table)==66 and table==sorted(set(table))
    assert all(n%19==0 and (n//19)%2 and n//19>=3 for n in prior)
    def prime(n):
        return n>1 and all(n%k for k in range(2,isqrt(n)+1))
    def semiprime(n):
        p = next(k for k in range(3,isqrt(n)+1,2) if n%k==0)
        return prime(p) and prime(n//p) and p*p!=n
    assert all(1<n<=150000 and n%2 and semiprime(n) for n in table)
    assert len(prior)==15 and sum(n%17==0 for n in table)==25
    assert all(n%17 or n not in prior for n in table)
    reader = read('../paper/paper.tex')
    ordered = [(int(n),c) for n,c in re.findall(r'(\d+)\$\^\{\\mathrm\{([LPDQB])\}\}\$',reader)]
    assert [n for n,c in ordered]==table
    factors = [int(n) for n in re.search(r'corresponding values of \$n\$ are ([0-9, ]+)\.',reader).group(1).split(',')]
    assert [19*c for c in factors]==prior
    triples = list(map(frozenset,combinations(range(7),3)))
    near = [{y for y in triples if len(x & y)==1} for x in triples]
    assert all(len(x&y)==9+9*(i==j) for i,x in enumerate(near) for j,y in enumerate(near))
    source = read('Table.lean')
    def label_code(text):
        names = {'trip':'J7.3.2','Link.twist91':'T91','Link.twist3875':'T3875',
                 'polar16':'V16','polar64':'V64','lines155':'L155'}
        def convert(t):
            t = t.strip('() ')
            if t[0]=='D':return t.split()[0]+'.'.join(t.split()[1:])
            return names.get(t,t.upper().replace(' ',''))
        return '*'.join(convert(f) for f in text.split('⊠'))
    cases = [(int(v),rule,label_code(x),label_code(y)) for rule,v,x,y in
             re.findall(r'⟨\.(\w+), (\d+), (.*?), (.*?)⟩',source)]
    rows = [tuple(re.sub(r'\\texttt\{([^}]+)\}',r'\1',f.strip())
                  for f in line[:-2].split('&')) for line in reader.splitlines()
            if re.match(r'^\d+ & (?:\d+|cycle|fixed) & ',line)]
    assert len(rows)==39 and all(len(row)==7 for row in rows)
    listed = []
    diag = []
    def validate(x,y,d,e):
        m,r = label(x)
        t,s = label(y)
        assert d*e*r*s==m*t and d*r+t!=e*s+m
        assert e!=1 or any(f[0]!='I' for f in y.split('*'))
        return m+t
    for row in rows:
        if row[2] in ('meet','disj'):
            N,v,rule,x,y,xs,ys = row
            N,v = int(N),int(v)
            assert (v,rule,x,y)==cases[len(listed)]
            m,r = label(x)
            t,s = label(y)
            assert xs==f'{m},{r}' and ys==f'{t},{s}'
            d = 2*(v-2) if rule=='meet' else comb(v-2,2)
            assert v>=5 and 2*m*t==d*r*s and (v-1)*(r+t)!=2*m+d*s
            assert v*m%comb(v,2)!=0 and N==v*m+comb(v,2)*t
            listed.append(N)
        elif row[1] in ('cycle','fixed'):
            N,how,d,e,x,y,values = row
            N,d,e = int(N),int(d),int(e)
            c = validate(x,y,d,e)
            if values=='---':
                assert how=='cycle' and N==c and N in (983,6599)
                continue
            for n in map(int,values.split(',')):
                assert n>=3 and n%2
                if how=='cycle':
                    assert c==N and d==2 and e in (1,2)
                    assert f'cycle{c} {n} ' in read('Corollaries.lean')
                else:
                    assert N==n*c and prime(n) and d%2==0 and (n-1)%d==0 and e in (1,d)
                diag.append(n*c)
        else:
            raise ValueError(row)
    assert listed==parse(source,'orders') and len(listed)==len(cases)==27
    assert sorted(diag)==parse(read('Corollaries.lean'),'additions') and len(diag)==22
    different = sorted(listed+[86683,119467])
    assert sum(n%17==0 for n in listed)==22 and 86683%17==0
    assert sorted(n for n in diag if n%17==0)==[25483,114223]
    assert different==parse(conclusion,'outside29')
    assert sorted(different+diag)==parse(conclusion,'here51')
    assert sorted(prior+different+diag)==table
    groups = {'L':prior,'D':sorted(diag),'P':listed,'Q':[86683],'B':[119467]}
    assert all([n for n,c in ordered if c==key]==group for key,group in groups.items())
    assert label('K15*K5*U13')==(975,224) and label('I2*K14')==(28,13)
    assert 85*975+136*28==86683 and 85*975%136 and 160*975*28==1500*224*13
    assert 619*(103+90)==119467 and 1854*5==103*90
    assert 3*16==4*2*6
    print('66 distinct odd semiprimes, 25 multiples of 17; partition 15 + 27 + 22 + 2 exact')


if __name__=='__main__':
    if not __debug__:
        sys.exit('Do not disable assertions')
    t0 = process_time()
    jobs = sys.argv[1:]
    if jobs[:1]==['figure']:
        if len(jobs)!=2:
            sys.exit('Usage: python3 checks/verify.py figure JOURNAL_PDF')
        journal_figure(Path(jobs[1]))
        sys.exit(0)
    for case in jobs or ('catalogue','small','pilot','disjoint','target','false','halves','labels','coupled','geometry'):
        if case=='catalogue':
            catalogue()
        elif case=='small':
            small_cases()
        elif case=='halves':
            sharp()
            equal_halves(6,'disj',1)
            equal_halves(5,'meet',6)
            equal_halves(6,'meet',4)
            equal_halves(4,'meet',1,True)
        elif case=='labels':
            binary_lines()
            signs()
            polar(3,27,10)
            polar(4,119,54)
        elif case=='coupled':
            paired(125,31,31,5,7,12)
            paired(7,13,3,3,5,4)
            paired(619,103,309,3,5,34)
        elif case=='geometry':
            quadrangle()
        else:
            verify(case)
    print('Passed. CPU seconds',round(process_time()-t0,3))
