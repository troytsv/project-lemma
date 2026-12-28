"""Exact scalar hypotheses of LatinRef.realized_repair in LatinRefActual.lean.

No board, draw or ordered layout is enumerated.
"""
from fractions import Fraction
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Assertions required")


def first_prime_above_square(a):
    # a is even. All possible odd divisors up to and including sqrt(p)
    # are checked for the first candidate that survives.
    assert a > 2 and a % 2 == 0
    for delta in range(1, 512, 2):
        p = a * a + delta
        if all(p % j for j in range(3, isqrt(p) + 1, 2)):
            return p
    raise AssertionError("No prime in the bounded test interval")


def main():
    # E = H m, z = id, tau = negation. T = {1,...,(p-1)/2} meets
    # each nonzero pair {j,-j} once. Rows and symbols both use T.
    m = 6
    C = m * m
    B = sum(gcd(u, v, m) == 1 for u in range(m) for v in range(m))
    assert (B, C) == (24, 36)
    K = C * 8 * (1 + isqrt(C - 1)) ** 3
    N = 15 * C
    cutoff = (2 * (K + 32 * N)) ** 2
    p = first_prime_above_square(8 * K)
    d = p - 1
    assert d % 2 == 0 and cutoff <= d
    k, n = B * (d // 2), C * (d // 2)
    mesh = 1 + isqrt(p - 2)
    assert (mesh - 1) ** 2 < d <= mesh ** 2
    eps = Fraction(1, mesh)
    rate = Fraction(B, C) * (1 + eps * K)
    pad = C * (3 + 32 * N)
    space = 3 * (4 * B + 2 * pad)
    t = 1 + isqrt(k - 1)

    def failures(q, s, bound):
        width = 262144 * q ** 2 * s
        tests = {
            "density": q * rate <= q - 1,
            "space": space <= 131072 * q * s,
            "hq": 2 <= q,
            "hs": 0 < s,
            "hw": 4 * width <= n,
            # n <= 2^e iff n-1 has at most e bits, including equality.
            "hn": (n - 1).bit_length() <= max(6 * s - 1, 0),
            "ht'": 0 < bound,
            "hk": k <= bound ** 2,
        }
        return {name for name, ok in tests.items() if not ok}

    # Keep s large enough that q = 3 fails only the density test.
    q, s = 4, 10
    eta = Fraction(1,8)
    assert K*K <= eta*eta*d and eps*K <= eta
    assert q*Fraction(B,C)*(1+eta) == q-1
    assert C*C <= 45*q*s and 3*(4*B+2*pad) <= 2910*C*C
    assert failures(q, s, t) == set()
    assert failures(3, s, t) == {"density"}
    assert failures(q, s, t - 1) == {"hk"}
    last = n // (4 * 262144 * q ** 2)
    assert failures(q, last, t) == set()
    assert failures(q, last + 1, t) == {"hw"}
    print(f"{m=} {B=} {C=} {K=} {N=} {cutoff=} {p=} {d=} {k=} {n=}")
    print(f"eps={eps} rate={rate} {pad=} {space=} {q=} {s=} {t=} last_s={last}")
    print("Scalar checks passed, isolated failures at q=3, t-1 and last_s+1")


if __name__ == "__main__":
    main()
