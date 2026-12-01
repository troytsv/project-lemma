"""Check the finite arithmetic in the independent four-point reflection proof."""

from fractions import Fraction
from itertools import combinations, permutations
from math import isqrt


# Each point is encoded by its slope and intercept as a function of x.
TEMPLATES = (
    ((0, 0), (0, 1), (0, 3), (1, 0)),
    ((0, 0), (0, 1), (1, 0), (1, 2)),
)


def reflections(points):
    return {2 * a - b for a, b in permutations(points, 2)}


def prime_divisors(number):
    remaining = abs(number)
    factors = set()
    for d in range(2, isqrt(remaining) + 1):
        if remaining % d == 0:
            factors.add(d)
            while remaining % d == 0:
                remaining //= d
    if remaining > 1:
        factors.add(remaining)
    return factors


def collision_parameters(template):
    forms = sorted({(2 * a - c, 2 * b - d)
                    for (a, b), (c, d) in permutations(template, 2)})[:8]
    if len(forms) != 8:
        raise ValueError('fewer than eight distinct affine forms')
    parameters = set()
    for (a, b), (c, d) in combinations(forms, 2):
        if abs(a - c) > 3 or abs(b - d) > 9:
            raise ValueError('affine coefficients exceed proof bounds')
        if a != c:
            parameters.add(Fraction(d - b, a - c))
    return sorted(parameters)


def check_template(template):
    parameters = collision_parameters(template)
    integer_cases = []
    exceptions = set()
    modular_cases = []
    for x in parameters:
        points = [a * x.numerator + b * x.denominator for a, b in template]
        outside = reflections(points)
        if len(set(points)) != 4 or set(points) & outside:
            continue
        if len(outside) < 8:
            raise ValueError(f'valid rational counterexample at {x}')
        integer_cases.append(f'{x}:{len(outside)}')
        for p in sorted({p for a, b in combinations(sorted(outside), 2)
                         for p in prime_divisors(a - b) if p >= 17}):
            exceptions.add(p)
            residues = [a % p for a in points]
            outside_mod = {r % p for r in reflections(residues)}
            admissible = len(set(residues)) == 4 and not set(residues) & outside_mod
            if admissible and len(outside_mod) < 8:
                raise ValueError(f'valid modular counterexample at x={x}, p={p}')
            result = str(len(outside_mod)) if admissible else 'excluded'
            modular_cases.append(f'{x}/{p}:{result}')
    print(f'{len(parameters)} rational parameters, {len(integer_cases)} admissible')
    print('  x:cardinality = ' + ', '.join(integer_cases))
    print(f'  {len(modular_cases)} modular checks at primes {sorted(exceptions)}')
    print('  x/p:cardinality = ' + ', '.join(modular_cases))


if __name__ == '__main__':
    for template in TEMPLATES:
        check_template(template)
