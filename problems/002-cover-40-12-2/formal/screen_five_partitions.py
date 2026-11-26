"""Exact integer upper-bound screening for n=20, one doubled low type.

Run with Python 3. No dependencies. A survivor is an excess profile that
passes these necessary inequalities, not a block design.
"""

from itertools import product
from time import process_time


def partitions(total, largest=5):
    if total == 0:
        yield ()
    for part in range(min(total, largest), 0, -1):
        for tail in partitions(total - part, part):
            yield (part, *tail)


def labels(parts, isolated):
    """Exchangeability allows singleton labels in descending index order."""
    singles = parts.count(1)
    for protected in range(singles + 1):
        for unprotected in range(min(isolated, singles - protected) + 1):
            yield (
                ("ordinary",) * (len(parts) - protected - unprotected)
                + ("isolated",) * unprotected
                + ("protected",) * protected
            )


def limits(parts, budget, tags):
    """Pairwise excess bounds from both rows' budgets and low containments."""
    size = len(parts)
    result = [[0] * size for _ in parts]
    for i in range(size):
        for j in range(i + 1, size):
            bound = min(3, budget[i] // parts[j], budget[j] // parts[i])
            if tags[i] == "protected" or tags[j] == "protected":
                bound = min(bound, 1)
            if tags[i] == "isolated" or tags[j] == "isolated":
                other = parts[j] if tags[i] == "isolated" else parts[i]
                if other >= 3:
                    bound = min(bound, 1)
                elif other == 2 or tags[i] == tags[j]:
                    bound = min(bound, 2)
            result[i][j] = result[j][i] = bound
    return result


CONTAINED = {"ordinary": (0,), "isolated": (1,), "protected": (1, 2)}


def row_upper(parts, budget, tags, upper):
    """Relax symmetry by maximizing the integer surcharge row by row."""
    total = 0
    for i, part in enumerate(parts):
        states = {0: 0}
        for j, multiplier in enumerate(parts):
            if i == j:
                continue
            next_states = {}
            for spent, deficit in states.items():
                for e in range(upper[i][j] + 1):
                    cost = spent + multiplier * e
                    if cost <= budget[i]:
                        loss = deficit + (multiplier if e in (1, 2) else 0)
                        next_states[cost] = min(loss, next_states.get(cost, loss))
            states = next_states
        scores = [
            360 * k - 73 * (budget[i] - spent) - 30 * deficit
            for spent, deficit in states.items()
            for k in CONTAINED[tags[i]]
            if spent + 3 * k <= budget[i]
        ]
        total += part * max(scores)
    return total


def exact_profiles(parts, budget, tags, upper, max_mixed):
    """Enumerate symmetric excess values, retaining integer resource counts."""
    edges = [
        (i, j) for i in range(len(parts)) for j in range(i + 1, len(parts))
        if upper[i][j]
    ]
    minimum = [3 * min(CONTAINED[tag]) for tag in tags]

    def visit(index, mixed, deficit, interactions):
        if index == len(edges):
            mixed_sum = sum(m * c for m, c in zip(parts, mixed))
            if mixed_sum > max_mixed:
                return
            force_one = set()
            for i, j, e in interactions:
                if e == 3 and parts[j] >= 4:
                    force_one.add(i)
                if e == 3 and parts[i] >= 4:
                    force_one.add(j)
            for counts in product(*(CONTAINED[tag] for tag in tags)):
                if any(c < 3 * k for c, k in zip(mixed, counts)):
                    continue
                # Apart from contained lows, a low excess is either 1 or 2.
                # A high row sharing four blocks with a repeated four-class
                # cannot have low excess 2: that low then pays 2 + 4 > 5.
                if any(counts[i] for i in force_one):
                    continue
                ones = sum(
                    m * (c if i in force_one else (c - 3 * k) % 2)
                    for i, (m, c, k) in enumerate(zip(parts, mixed, counts))
                )
                score = 360 * sum(counts) - 73 * mixed_sum - 30 * deficit - 120 * ones
                yield score, interactions, mixed, deficit, counts, ones
            return
        i, j = edges[index]
        bound = min(
            upper[i][j],
            (mixed[i] - minimum[i]) // parts[j],
            (mixed[j] - minimum[j]) // parts[i],
        )
        for e in range(bound + 1):
            remaining = list(mixed)
            remaining[i] -= parts[j] * e
            remaining[j] -= parts[i] * e
            extra = 2 * parts[i] * parts[j] if e in (1, 2) else 0
            yield from visit(
                index + 1, tuple(remaining), deficit + extra, (*interactions, (i, j, e))
            )

    yield from visit(0, budget, 0, ())


def passes(score, twins, bonus):
    # (R-20)/4 + score/240 >= 499/63 + 52-Q.
    return 63 * (60 * (twins - 20) + score) >= 240 * (499 + 63 * (52 - bonus))


def main():
    start = process_time()
    all_parts = list(partitions(20))
    print(f"Partitions of 20 with parts at most 5: {len(all_parts)}")
    for bonus in (44, 48, 52):
        triple_edges = (bonus - 12) // 4
        isolated = 21 - 2 * triple_edges
        row_survivors = set()
        survivors = {}
        for parts in all_parts:
            twins = sum(m * (m - 1) for m in parts)
            budget = tuple(20 - 4 * m for m in parts)
            for tags in labels(parts, isolated):
                upper = limits(parts, budget, tags)
                # Exact LL excess is at least Q-6, so mixed excess <= 106-Q.
                minimum_mixed = sum(
                    m * max(0, b - sum(p * u for p, u in zip(parts, row)))
                    for m, b, row in zip(parts, budget, upper)
                )
                if minimum_mixed > 106 - bonus:
                    continue
                if not passes(row_upper(parts, budget, tags, upper), twins, bonus):
                    continue
                row_survivors.add(parts)
                for profile in exact_profiles(parts, budget, tags, upper, 106 - bonus):
                    if passes(profile[0], twins, bonus):
                        survivors.setdefault(parts, []).append((tags, profile))
        print(f"Q={bonus}: {len(row_survivors)} row-bound survivors: {sorted(row_survivors)}")
        print(f"Q={bonus}: {len(survivors)} symmetric survivors")
        for parts, profiles in survivors.items():
            print(f"  {parts}: {len(profiles)} labeled profiles")
            for tags, (score, interactions, mixed, deficit, counts, ones) in profiles:
                positive = tuple((i, j, e) for i, j, e in interactions if e)
                print(f"    {tags=} {score=} {positive=} {mixed=} {deficit=} {counts=} {ones=}")
    print(f"CPU seconds: {process_time() - start:.6f}")


if __name__ == "__main__":
    main()
