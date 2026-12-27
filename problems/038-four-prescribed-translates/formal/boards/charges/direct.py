"""Independent checks on finite abelian groups, counting only pairs of input elements.

These are falsification controls, not steps of the proof.
"""
from collections import Counter
from itertools import combinations, product
from math import prod
import sys


def need(ok, why):
    if not ok:
        raise ValueError(why)


class Table:
    def __init__(self, *orders):
        self.orders = orders
        self.points = list(product(*(range(m) for m in orders)))
        self.keys = {x:i for i,x in enumerate(self.points)}
        self.all = range(prod(orders))
        self.plus = [[self.keys[tuple((u+v)%n for u,v,n in zip(x,y,orders))]
                      for y in self.points] for x in self.points]
        self.neg = [row.index(0) for row in self.plus]

    def full(self, a):
        P = self.plus
        return all(x == y == z or P[x][z] != P[y][y] for x,y,z in product(a,repeat=3))

    def weak(self, a):
        P = self.plus
        return all(len({x,y,z}) < 3 or P[x][z] != P[y][y] for x,y,z in product(a,repeat=3))

    def free_sets(self, size=None):
        sizes = [size] if size is not None else range(len(self.points)+1)
        for n in sizes:
            for a in combinations(self.all,n):
                if self.full(a):
                    yield a

    def check(self, s, t):
        need(self.full(s) and self.full(t) and len(set(t))==4, "strong hypotheses")
        b, odd, gap = self.stats(s,t)
        return b, odd, gap

    def stats(self, s, t):
        d = Counter(self.plus[x][y] for x in s for y in t)
        m = Counter(d.values())
        return len(d), m[1]+m[3], len(d)-2*len(s)

    def rectangle(self,t):
        # A diagonal with the same sum on both sides.
        return any(self.plus[t[0]][t[j]] == self.plus[t[1+j%3]][t[1+(j+1)%3]]
                   for j in (1,2,3))

    def exhaust(self):
        F = list(self.free_sets())
        tested = separate = equality = recovered = 0
        covered = set()
        for t in F:
            if len(t) != 4:
                continue
            P = self.plus
            shifts = [{P[x][y] for x in self.all} for y in t]
            need(all(len(u)==len(self.all) for u in shifts),"permutations")
            distinct = len({P[i][self.neg[j]] for i in t for j in t if i!=j})==12
            need(distinct != self.rectangle(t), ("shape", self.orders, t))
            for s in F:
                tested += 1
                n = len(s)
                values = Counter(P[x][i] for x in s for i in t)
                m = Counter(values.values())
                b = len(values)
                d = b-2*n
                need(d>=0 and m[1]<=4*d and m[3]<=2*d and m[1]+m[3]<=6*d,"columns")
                covered.update(m)
                if distinct:
                    separate += 1
                    need(n<=5*m[1]+2*m[3]<=24*d and 49*n<=24*b,"outside rectangles")
                if n and not d:
                    equality += 1
                    need(m==Counter({2:2*n}),"all double")
                if 24*d<n:
                    recovered += 1
                    need(not distinct,"rectangle forced")
        need(tested and 1 in covered and 2 in covered,"vacuous")
        print("table",self.orders,"sets",len(F),"pairs",tested,"distinct",separate,
              "equality",equality,"small",recovered,"multiplicities",sorted(covered))
        return tested,separate,equality


def powers(a):
    return (s for i in range(len(a)+1) for s in combinations(a,i))


def boundary():
    f = Table(3,3)
    arm = [(0,1),(0,2),(1,0),(2,0)]
    unit = [(0,0),(1,0),(0,1),(1,1)]
    good = [f.keys[p] for p in arm]
    bad = [f.keys[p] for p in unit]
    need(f.check(good,bad)==(8,0,0) and f.rectangle(bad),"genuine rectangle")
    need(f.check([],bad)==(0,0,0),"empty row set")
    for X in (good,bad):
        for s in powers(X):
            _,_,gap = f.check(s,bad)
            need((gap==0)==(not s or set(s)==set(good)),("subsets",s,gap))
    # Fixed last coordinates of the shifts keep the sum map in
    # one fibre per input fibre. Test the complete unprojected sets too.
    plane = Table(3,3,3,3,3)
    t = [plane.keys[p+(0,0,0)] for p in unit]
    for k in (1,5,6,7):
        index = list(product((0,1),repeat=3))[:k+1]
        rows = [plane.keys[p+i] for i in index[:-1] for p in arm]
        fault = [plane.keys[p+index[-1]] for p in unit]
        b,_,d = plane.check(rows+fault,t)
        need((b,d)==(8*k+9,1) and plane.check(rows,t)==(8*k,0,0),"one faulty square")
        need((24*d<len(rows)+4)==(k>5),"strict bound")
        print("arms+fault",k,"rows",len(rows)+4,"distinct sums",b,"excess",d)
    print("PASS every equality subset of a faulty square is empty; 24, 28 and 32 rows covered")


def falsify():
    f=Table(3,3,2)
    s=[f.keys[(i,j,k)] for i,j in [(0,1),(0,2),(1,0),(2,0)] for k in (0,1)]
    t=[f.keys[p] for p in [(0,0,0),(1,0,0),(0,1,0),(1,1,1)]]
    need(f.weak(s) and not f.full(s) and f.full(t) and not f.rectangle(t),"repeated endpoint")
    need(len({f.plus[i][f.neg[j]] for i in t for j in t if i!=j})==12,"twelve")
    need(f.stats(s,t)==(16,0,0),"failure without strong S")
    g=Table(13)
    rows,shifts=(0,1,3,4),(0,1,2,3)
    need(g.full(rows) and not g.full(shifts) and g.stats(rows,shifts)[1]>0
         and g.stats(rows,shifts)[2]==0,"failure of odd count without strong T")
    h=Table(2,2)
    need(h.weak(h.all) and not h.full(h.all) and h.stats(h.all,h.all)==(4,0,-4),"both weak")
    print("PASS adverse rows and shifts, repeated endpoints, wrong double-only inference")


if __name__=="__main__":
    need(sys.argv[1:] in ([],["sample"]),"options")
    falsify()
    boundary()
    field=Table(3,3).exhaust()
    need(field[1]==0 and field[2]==486,"field check")
    if sys.argv[1:]!=["sample"]:
        cyclic=Table(13).exhaust()
        need(cyclic[1]>0 and cyclic[2]==0,"separate cyclic")
        more=Table(14).exhaust()
        need(more[1]>0 and more[2]==0,"even cyclic separate")
    print("PASS literal controls")
