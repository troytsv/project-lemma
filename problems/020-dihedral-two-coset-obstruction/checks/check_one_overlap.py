"""Check both planted physical orientations and the small quotient domains."""

from itertools import product
from time import process_time

from check_witnesses import check as check_physical_basis


def convolution(left, right, modulus=None):
    n = len(left)
    counts = tuple(sum(left[i] * right[(shift - i) % n] for i in range(n))
                   for shift in range(n))
    if modulus is not None:
        return tuple(count % modulus for count in counts)
    return counts


def convolution_power(vector, exponent, modulus):
    result = (1,) + (0,) * (len(vector) - 1)
    while exponent:
        if exponent & 1:
            result = convolution(result, vector, modulus)
        exponent >>= 1
        if exponent:
            vector = convolution(vector, vector, modulus)
    return result


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail


def profiles(total, p):
    for center_pairs, *tails in compositions(total // 2, (p + 1) // 2):
        yield (total % 2 + 2 * center_pairs, *tails, *reversed(tails))


def mixed_mates(alpha, b):
    p = len(alpha)
    # Frobenius in F_p[C_p] gives alpha**p = |A| times the identity.
    scale = pow(sum(alpha), -1, p)
    base = tuple(scale * value % p for value in convolution_power(alpha, p - 1, p))
    missing = b - sum(base)
    assert b < 2 * p
    if missing == 0:
        return (base,)
    if missing == p:
        return tuple(base[:i] + (p,) + base[i + 1:]
                     for i, coefficient in enumerate(base) if coefficient == 0)
    return ()


def stages(alpha, beta):
    p = len(alpha)
    a, b = sum(alpha), sum(beta)
    aa, bb = convolution(alpha, alpha), convolution(beta, beta)
    rotation = tuple(x + y - (a + b) * (i == 0)
                     for i, (x, y) in enumerate(zip(aa, bb)))
    raw = all(c >= p - (i == 0) for i, c in enumerate(rotation))
    excess_doubled = tuple(
        aa[i] + bb[i] + alpha[i * pow(2, -1, p) % p]
        + beta[i * pow(2, -1, p) % p] - 2 * p - (a + b - 1) * (i == 0)
        for i in range(p)
    )
    assert all(value % 2 == 0 for value in excess_doubled)
    assert sum(excess_doubled) == 4 * p
    parity = min(excess_doubled) >= 0
    possible_common_classes = tuple(
        i for i in range((p + 1) // 2)
        if alpha[i] and beta[i]
        and (i or min(alpha[0] - a % 2, beta[0] - b % 2) >= 2)
        and excess_doubled[2 * i % p] >= (2 if i else 4)
    ) if parity else ()
    return raw, parity, possible_common_classes


def quotient_test(p, a, b):
    examined = mixed = raw_count = parity_count = overlap_count = 0
    for alpha in profiles(a, p):
        examined += 1
        for beta in mixed_mates(alpha, b):
            if convolution(alpha, beta) != ((p + 1,) + (p,) * (p - 1)):
                continue
            mixed += 1
            raw, parity, common = stages(alpha, beta)
            raw_count += raw
            parity_count += parity
            overlap_count += bool(common)
    result = examined, mixed, raw_count, parity_count, overlap_count
    print(f"p={p}: {result} for total / mixed / raw rotation / parity / common overlap")
    return result


def factorizations(value):
    yield (value,)
    for first in range(2, value):
        if value % first == 0:
            yield from ((first, *tail) for tail in factorizations(value // first))


def dbns(a, b):
    for first, second in ((a, b), (b, a)):
        for a_radices, b_radices in product(factorizations(first), factorizations(second)):
            if len(a_radices) != len(b_radices):
                continue
            radices = tuple(r for pair in zip(a_radices, b_radices) for r in pair)
            factors = [{0}, {0}]
            stride = 1
            for i, radix in enumerate(radices):
                factors[i % 2] = {x + digit * stride for x in factors[i % 2]
                                  for digit in range(radix)}
                stride *= radix
            yield radices, *factors


def dbns_test(p, a, b):
    n = p * p
    candidates = list(dbns(a, b))
    for radices, left, right in candidates:
        mixed = [0] * n
        for x, y in product(left, right):
            mixed[(x + y) % n] += 1
        assert mixed == [2] + [1] * (n - 1)
        rotation = {(x - y) % n for factor in (left, right) for x, y in product(factor, repeat=2)}
        if p == 3:
            assert len(rotation) == n
        else:
            assert len(rotation) < n
            if radices[0] >= 3 and radices[1] >= 3:
                assert radices[0] + 1 not in rotation
        print(f"p={p}: DBNS {radices}, {len(rotation)}/{n} rotation values")


if __name__ == "__main__":
    start = process_time()
    check_physical_basis(3, (1, 8), (0, 1, 4, 5, 8), (2, 3))
    check_physical_basis(3, (0, 1, 4, 5, 8), (1, 8), (3, 2))
    assert quotient_test(3, 2, 5) == (2, 1, 1, 1, 1)
    assert quotient_test(7, 5, 10) == (10, 3, 3, 0, 0)
    assert quotient_test(13, 10, 17) == (462, 39, 30, 0, 0)
    for s in (1, 2, 3, 5):
        p = s * (s + 1) + 1
        dbns_test(p, p - s, p + s + 1)
    print(f"CPU seconds: {process_time() - start:.3f}")
