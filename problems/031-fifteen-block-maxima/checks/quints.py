"""Independent, exact check of the final three-repeat calculation.

Use Python 3.10 or later with assertions enabled. Rows are affine polynomials
in a,b,c,d,e,delta with the constant last. An inequality has value <= 0.
"""
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd

if not __debug__:
    raise RuntimeError("enable assertions")

labels = range(5)
pairs = tuple(combinations(labels, 2))
triples = tuple(combinations(labels, 3))
graphs = ("ab ab ab", "ab ab ac", "ab ab cd", "ab ac ad",
          "ab ac bc", "ab ac bd", "ab ac de")


def parse(s):
    return tuple(tuple(ord(c)-97 for c in p) for p in s.split())


def canonical(g):
    return min(tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in g))
               for p in permutations(labels))


def combination(*terms):
    return tuple(sum(c*r[j] for c, r in terms) for j in range(7))


def cancel(a, b, j):
    """Zero column j in a. Preserve the sign of every inequality."""
    assert b[j]
    m = abs(b[j])
    n = -a[j] if b[j] > 0 else a[j]
    raw = combination((m, a), (n, b))
    assert raw[j] == 0
    d = gcd(*raw) or 1
    return tuple(x//d for x in raw)


def possible(equations, bounds):
    # Use equalities first, leaving at most two free coordinates.
    equations, bounds = list(equations), list(bounds)
    while equations:
        b = equations.pop()
        if not any(b[:-1]):
            if b[-1]:
                return False
            continue
        j = next(i for i, x in enumerate(b[:-1]) if x)
        equations = [cancel(a, b, j) if a[j] else a for a in equations]
        bounds = [cancel(a, b, j) if a[j] else a for a in bounds]
    free = [j for j in range(6) if any(r[j] for r in bounds)]
    assert len(free) <= 2
    for j in free:
        pos = [r for r in bounds if r[j] > 0]
        neg = [r for r in bounds if r[j] < 0]
        bounds = [r for r in bounds if not r[j]]
        # Every lower bound must be at most every upper bound.
        bounds.extend(cancel(u, l, j) for u, l in product(pos, neg))
    assert all(not any(r[:-1]) for r in bounds)
    return all(r[-1] <= 0 for r in bounds)


def form(indices, t, const):
    return tuple(indices.count(i) for i in labels)+(t, const)


def system(g, charges):
    eq = [form(labels, 4, -126)]
    le = [form((), -1, 0), form((), 4, -9), form(charges, 30, -38)]
    costs = []
    for i in labels:
        n = charges.count(i)
        others = [u+v-i for u, v in g if i == u or i == v]
        v = form(4*[i]+others, 1, -129)  # negative of the four-cost f_i
        if not n:
            eq.append(v)
        else:
            le += [v, combination((-3, v), (n, form([i], 1, -51)))]
        le += [combination((-1, form([i], 4, -14)))]
        costs.append((-1, v))
    return eq, le, combination(*costs)


def triple_test(eq, le, f, E, forbidden):
    for t in triples:
        if any(u in t and v in t for u, v in forbidden):
            continue
        hi = form(t, 0, -78)
        lo = combination((-1, hi), (-1, f))
        if len(forbidden)+E <= 2:
            ok = possible(eq+[hi], le)
        elif E <= 1:
            ok = possible(eq+[hi], le) or possible(eq+[lo], le)
        else:
            ok = possible(eq, le+[lo, hi])
        if ok:
            return True
    return False


def level(g, charges, relax=False):
    eq, le, f = system(g, charges)
    if not possible(eq, le):
        return 0
    E = len(charges)
    # Fix one full triple first. A test returns True if SOME solution
    # survives it. Different tests need not use the same weights.
    ends = [eq+[form(t, 0, -78)] for t in triples
            if possible(eq+[form(t, 0, -78)], le)]
    if not ends:
        return 1
    unused = [p for p in pairs if p not in g]
    for n in (1, 2):
        for forbidden in combinations(unused, n):
            ends = [sys for sys in ends if
                    triple_test(sys, le, f, 2 if relax else E, forbidden)]
            if not ends:
                return n+1
    return 4


def value(row, nums, den):
    return sum(c*x for c, x in zip(row, (*nums, den), strict=True))


def controls():
    # The first example admits a full triple but fails a two-pair test.
    # The second needs the exact cost of a sole charged contact.
    for graph, contacts, nums, den in [
        ("ab ac bd", (0, 0), (72, 84, 111, 108, 129, 0), 4),
        ("ab ab cd", (4,), (2340, 2340, 2808, 2808, 3354, 21), 109)
    ]:
        g = parse(graph)
        eq, le, f = system(g, contacts)
        check = lambda r: value(r, nums, den)
        assert all(check(r) == 0 for r in eq)
        assert all(check(r) <= 0 for r in le)
        assert check(form((0, 2, 4), 0, -78)) == 0
        assert check(f) > 0 and level(g, contacts) == 3
    assert level(parse("ab ab cd"), (4,), relax=True) == 4
    assert possible([form([0], 0, -2)], [form([0], 0, -2)])
    assert not possible([form([0], 0, -3)], [form([0], 0, -2)])
    assert not possible([], [form([0], 0, -1),
                             combination((-1, form([0], 0, -2)))])


def main():
    all_graphs = list(combinations_with_replacement(pairs, 3))
    assert len(all_graphs) == 220
    assert {canonical(g) for g in all_graphs} == set(map(parse, graphs))
    count = [0]*5
    for label in graphs:
        g = parse(label)
        rows = [level(g, e) for n in range(3)
                for e in combinations_with_replacement(labels, n)]
        assert len(rows) == 21
        stats = [sum(i >= j for i in rows) for j in range(5)]
        count = [a+b for a, b in zip(count, stats)]
        print(label, *stats)
    print("total", *count)
    assert count == [147, 21, 10, 4, 0]
    controls()
    print("controls passed")


if __name__ == "__main__":
    main()
