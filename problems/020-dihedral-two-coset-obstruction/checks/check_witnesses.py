"""Check the order-50 witnesses and the order-98 control as permutations."""


def rotation(n, i):
    return tuple((x + i) % n for x in range(n))


def reflection(n, i):
    return tuple((-x - i) % n for x in range(n))


def inverse(permutation):
    result = [0] * len(permutation)
    for index, image in enumerate(permutation):
        result[image] = index
    return tuple(result)


def compose(first, second):
    return tuple(first[x] for x in second)


def check(p, rotations, reflections, quotient_sizes):
    n = p * p
    group = {rotation(n, i) for i in range(n)} | {reflection(n, i) for i in range(n)}
    basis = {rotation(n, i) for i in rotations} | {reflection(n, i) for i in reflections}
    assert len(group) == 2 * n
    assert len(basis) == 2 * p + 1
    residues = [set(), set()]
    for element in basis:
        is_reflection = (element[1] - element[0]) % n == n - 1
        exponent = -element[0] if is_reflection else element[0]
        residues[is_reflection].add(exponent % p)
    assert tuple(map(len, residues)) == quotient_sizes
    inv = {element: inverse(element) for element in basis}

    def quotients(subset):
        return {compose(x, inv[y]) for x in subset for y in subset}

    assert quotients(basis) == group
    omissions = [len(group - quotients(basis - {element})) for element in basis]
    assert min(omissions) > 0
    print(f"p={p}, quotient support {quotient_sizes}: all {2*n} elements covered, "
          f"each deletion misses at least {min(omissions)}")


if __name__ == "__main__":
    check(5, (0, 24, 20, 14, 10), (0, 4, 5, 6, 13, 22), (2, 5))
    check(5, (0, 21, 20, 19, 12, 3), (0, 1, 5, 11, 15), (5, 2))
    check(7, (0, 7, 14, 21, 28, 35, 42), (0, 1, 2, 10, 39, 47, 34, 28), (1, 7))
