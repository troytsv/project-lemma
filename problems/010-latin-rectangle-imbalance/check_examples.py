"""Check the finite bound with integer arithmetic on literal Latin rectangles."""
from itertools import combinations, permutations


def check(rows):
    # Rows list the symbols left to right. The mathematical formula uses their inverse ranks.
    k, n = len(rows), len(rows[0])
    assert all(sorted(row) == list(range(n)) for row in rows)
    assert all(len(set(col)) == k for col in zip(*rows))
    positions = [[row.index(u) for u in range(n)] for row in rows]
    weights = [(2 * r + 1 < n) - (2 * r + 1 > n) for r in positions[0]]
    assert sum(weights) == 0
    pairs = list(combinations(range(n), 2))
    dist = [sum(abs(pos[u] - pos[v]) for pos in positions) for u, v in pairs]
    triple_imbalance = sum(abs(3 * d - k * (n + 1)) for d in dist)
    energies = []
    for row, pos in zip(rows, positions):
        energy = -2 * sum(weights[u] * weights[v] * abs(pos[u] - pos[v]) for u, v in pairs)
        prefix = 0
        cut_energy = 0
        for symbol in row:
            cut_energy += 2 * prefix * prefix
            prefix += weights[symbol]
        assert energy == cut_energy and energy >= 0
        energies.append(energy)
    assert 6 * energies[0] == n * (n * n + (2 if n % 2 == 0 else -1))
    assert 2 * triple_imbalance >= 3 * sum(energies) - k * (n + 1) * sum(x*x for x in weights)
    assert 4 * triple_imbalance >= n**3 - n - 2*k*n*(n+1)


def main():
    total = 0
    for n in range(2, 9):
        identity = tuple(range(n))
        count = 0
        for row in permutations(identity):
            if all(i != j for i, j in enumerate(row)):
                check([identity, row])
                count += 1
        print(f"n={n}: checked all {count} two-row rectangles up to symbol relabelling")
        total += count
    cyclic = 0
    for n in range(1, 32):
        # Reverse the naming order to exercise an arbitrary first row.
        rows = [tuple((offset-j) % n for j in range(n)) for offset in range(n)]
        for k in sorted({1, (n+1)//2, n}):
            check(rows[:k])
            cyclic += 1
    print(f"PASS: {total} normalized two-row rectangles and {cyclic} cyclic multirow controls")


if __name__ == "__main__":
    main()
