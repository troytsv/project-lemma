"""Check the capped-distance lower bound independently on ordinary Latin rows."""
from itertools import combinations, permutations
from random import Random


def check(rows):
    n = len(rows[0])
    assert all(sorted(row) == list(range(n)) for row in rows)
    assert all(a != b for a, b in zip(*rows))
    rank = [{v: i for i, v in enumerate(row)} for row in rows]
    m = (n-2)//3
    cap = n-m
    weights = [(2*rank[0][i]+1<n) - (2*rank[0][i]+1>n) for i in range(n)]
    imbalance3 = tail = capped = first = 0
    for u,v in combinations(range(n), 2):
        a,b = (abs(r[u]-r[v]) for r in rank)
        imbalance3 += abs(3*(a+b)-2*(n+1))
        tail += max(b-cap,0)
        product = weights[u]*weights[v]
        first -= 2*product*a
        capped -= 2*product*min(b,cap)
    assert 6*tail == m**3-m and capped >= 0
    assert 3*(first+capped+2*tail) <= 2*imbalance3+2*(n+1)*n
    assert 4*imbalance3 >= n**3 - n - 4*n*(n+1) + 2*(m**3-m)


if __name__ == "__main__":
    count = 0
    for n in range(2,9):
        first = tuple(range(n))
        for second in permutations(first):
            if all(a!=b for a,b in zip(first,second)):
                check((first,second))
                count += 1
    rng = Random(11001)
    bigger = 0
    for n in (12,19,32,65,96,127):
        first = list(range(n))
        rng.shuffle(first)
        for shift in (1,n//3,n-1):
            check((first,first[shift:]+first[:shift]))
            bigger += 1
        for _ in range(5):
            second = first.copy()
            while True:
                rng.shuffle(second)
                if all(a!=b for a,b in zip(first,second)): break
            check((first,second))
            bigger += 1
    print(f"PASS: {count} two-row rectangles up to symbol relabelling for n=2..8")
    print(f"PASS: {bigger} larger cyclic and seeded derangements through n=127")
