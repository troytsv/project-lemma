"""Search for projected rank-five witnesses and write exact rational JSON."""

import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
from time import process_time

F = Fraction
OUTPUT = Path(__file__).with_name("witnesses.json")
BUDGET = (0, 16, 12, 8, 4)
SPECIAL = (5, 4) + (1,) * 11


def partitions(total, largest=5):
    if total == 0:
        yield ()
    for size in range(1, min(largest, total) + 1):
        for rest in partitions(total - size, size):
            yield (size, *rest)


def score(count, saturated, weights, fraction, transfer=0):
    projection = fraction(saturated, 36 - 6 * saturated)
    low_norm = fraction(44, 15) - projection
    high_norm = fraction(10, 3) - 4 * projection
    low_shift = fraction(1, 15) + projection
    mixed_shift = fraction(1, 3) + 2 * projection
    high_shift = fraction(2, 3) + 4 * projection
    low_linear = 1 - 2 * low_shift
    total_weight = sum(count[i] * weights[i] for i in range(1, 5))
    square_weight = sum(count[i] * weights[i] ** 2 for i in range(1, 5))
    energy = (
        20 * low_norm**2 + 380 * low_shift**2 + 100 * low_linear + 52
        + 40 * mixed_shift**2 * total_weight + high_shift**2 * total_weight**2
        + (high_norm**2 - high_shift**2) * square_weight
    )
    for i in range(1, 5):
        if count[i] == 0:
            continue
        weight = weights[i]
        budget = BUDGET[i]
        slack = 2 * weight * (min(3, 5 // i) - 2 * mixed_shift) - i * low_linear
        dp = [0] + [None] * budget
        for j in range(1, 5):
            cap = min(3, budget // j, BUDGET[j] // i)
            direction = {(1, 4): 1, (4, 1): -1}.get((i, j), 0)
            gains = [
                (e * j, weight * weights[j] * (e**2 - 2 * high_shift * e)
                 + direction * transfer * e - slack * e * j)
                for e in range(1, cap + 1)
            ]
            for _ in range(count[j] - (i == j)):
                for spent in range(budget, 0, -1):
                    for cost, gain in gains:
                        if cost > spent or dp[spent - cost] is None:
                            continue
                        value = dp[spent - cost] + gain
                        if dp[spent] is None or value > dp[spent]:
                            dp[spent] = value
        energy += count[i] * (slack * budget + max(value for value in dp if value is not None))
    trace = 20 * low_norm + high_norm * total_weight
    return trace**2 / (14 - saturated) - energy


def candidates(count):
    yield (0, 0, 0, 0, 0)
    for value in (.1, .2, .3, .4, .6, .8, 1., 1.2, 1.5, 2.):
        for i in range(1, 5):
            if count[i] == 0:
                continue
            yield tuple(value if j == i else 0 for j in range(5))
            yield tuple(value if j >= i and count[j] else 0 for j in range(5))
            yield tuple(value * j if j >= i and count[j] else 0 for j in range(5))
            yield tuple(value / j if j >= i and count[j] else 0 for j in range(5))


def find_weights(count, saturated):
    def evaluate(weights):
        return score(count, saturated, weights, lambda a, b: a / b)

    best_margin = float("-inf")
    best_weights = None
    for weights in candidates(count):
        gap = evaluate(weights)
        if gap > 1e-5:
            return weights
        if gap > best_margin:
            best_margin, best_weights = gap, weights
    for step in (.5, .25, .125, .0625, .03125, .015625):
        for _ in range(12):
            previous = best_margin
            for i in range(1, 5):
                if count[i] == 0:
                    continue
                for delta in (-step, step):
                    current = best_weights[i] + delta
                    if not 0 <= current <= 8:
                        continue
                    weights = best_weights[:i] + (current,) + best_weights[i + 1:]
                    gap = evaluate(weights)
                    if gap > 1e-5:
                        return weights
                    if gap > best_margin + 1e-8:
                        best_margin, best_weights = gap, weights
            if best_margin == previous:
                break
    raise ValueError(f"no witness for {count} with {saturated} saturated fibers")


def main():
    start = process_time()
    receipts = []
    for partition in sorted(partitions(20), reverse=True):
        frequencies = Counter(partition)
        count = tuple(frequencies[i] for i in range(5))
        saturated = frequencies[5]
        if partition == SPECIAL:
            weights = (F(0), F(9, 50), F(0), F(0), F(43, 50))
            transfer = F(-1, 10)
        else:
            weights = tuple(F(value).limit_denominator(10000)
                            for value in find_weights(count, saturated))
            transfer = F(0)
        gap = score(count, saturated, weights, F, transfer)
        if gap <= 0:
            raise ValueError(f"nonpositive exact margin for {partition}: {gap}")
        receipts.append(dict(partition=partition, weights=[str(w) for w in weights[1:] + (F(0),)],
                             t="0", dual=str(transfer), margin=str(gap)))
    if len(receipts) != 192:
        raise ValueError(f"partition generator returned {len(receipts)} partitions")
    OUTPUT.write_text("[\n" + ",\n".join("  " + json.dumps(row) for row in receipts) + "\n]\n",
                      encoding="utf-8")
    print(f"Generated {len(receipts)} witnesses. CPU {process_time() - start:.3f} s.")


if __name__ == "__main__":
    main()
