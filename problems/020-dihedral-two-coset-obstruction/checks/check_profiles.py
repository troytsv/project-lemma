"""Count cyclic fibre-size profiles by transitions and check the two permitted shapes."""
from collections import defaultdict
from time import process_time


def count_profiles(p, u, v, total):
    """Count labelled rows. A state remembers the last entry, weight, and occurrence of zero."""
    accepted = rejected = 0
    for first in range(min(p, total) + 1):
        states = {(first, first, first == 0): 1}
        for _ in range(1, p):
            next_states = defaultdict(int)
            for (previous, used, has_zero), count in states.items():
                least = max(0, (p - v * previous + u - 1) // u)
                for entry in range(least, min(p, total - used) + 1):
                    next_states[entry, used + entry, has_zero or entry == 0] += count
            states = next_states
        for (last, used, has_zero), count in states.items():
            if used == total and u * first + v * last >= p:
                permitted = not has_zero and (total == p or (total == p + 1 and u + v == p))
                if permitted:
                    accepted += count
                else:
                    rejected += count
    return accepted, rejected


def check(p):
    shapes = profiles = 0
    for u in range(1, p + 1):
        for v in range(1, u + 1):
            total = 2 * p + 1 - u - v
            if (u + v) * total < p * p:
                continue
            shapes += 1
            accepted, rejected = count_profiles(p, u, v, total)
            assert rejected == 0, (p, u, v, rejected)
            expected = 1 if total == p else (p if total == p + 1 else 0)
            assert accepted == expected, (p, u, v, accepted, expected)
            profiles += accepted
    print(f"p={p}: {shapes} component splits and fibre sizes; {profiles} labelled profiles")


if __name__ == "__main__":
    start = process_time()
    for prime in (7, 11, 13):
        check(prime)
    print(f"Independent quotient-profile checks passed in {process_time() - start:.2f} CPU seconds.")
