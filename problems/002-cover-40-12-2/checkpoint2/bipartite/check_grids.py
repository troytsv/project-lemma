"""Exercise the integer variance bound and both grid constructions without any solver."""
from itertools import product

def partitions(size, groups):
    return [set(range(i * size // groups, (i+1) * size // groups)) for i in range(groups)]

def check():
    for n in range(1, 13):
        deviations = range(-2*n, 2*n+1)
        cheapest = {0: 0}
        for _ in range(9):
            next_costs = {}
            for total, cost in cheapest.items():
                for d in deviations:
                    new_cost = cost + d*d
                    if new_cost <= 4*n*n:
                        key = total + d
                        next_costs[key] = min(next_costs.get(key, new_cost), new_cost)
            cheapest = next_costs
        assert (max(cheapest) >= 6*n) == (n % 3 == 0)
        assert all(a+b > -4*n for a,b in product(deviations,repeat=2) if a*a+b*b<=4*n*n)
        for r,s,capacity in [(2,5,12*n),(3,3,12*n+int(n%3!=0))]:
            blocks = list(product(partitions(16*n,r), partitions(20*n,s)))
            assert max(len(a)+len(b) for a,b in blocks) == capacity
            assert {pair for a,b in blocks for pair in product(a,b)} == set(product(range(16*n),range(20*n)))
    print("Verified cross-pair grids and integer variance bounds at scales 1 through 12.")

if __name__=="__main__":
    check()
