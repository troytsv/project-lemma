"""Verify the literal witnesses by composing permutations of a regular polygon."""
from itertools import product

WITNESSES = {
    3: (0, 1, 2, 6),
    5: (0, 1, 2, 3, 19, 15),
    7: (0, 1, 2, 10, 39, 47, 34, 28),
}


def inverse(perm):
    result = [0] * len(perm)
    for position, image in enumerate(perm):
        result[image] = position
    return tuple(result)


def quotients(elements):
    return {
        tuple(left[i] for i in right_inverse)
        for left, right_inverse in product(elements, map(inverse, elements))
    }


def check(p, reflection_indices):
    n = p * p
    rotations = [tuple((x + k) % n for x in range(n)) for k in range(n)]
    reflections = [tuple((-x - k) % n for x in range(n)) for k in range(n)]
    group = set(rotations + reflections)
    witness = rotations[::p] + [reflections[k] for k in reflection_indices]
    if len(group) != 2*n or len(set(witness)) != 2*p+1 or quotients(witness) != group:
        raise ValueError(f"Invalid difference basis at order {2*n}")
    for position in range(len(witness)):
        if quotients(witness[:position] + witness[position+1:]) == group:
            raise ValueError(f"Unexpected deletion control at position {position}")
    print(f"PASS order {2*n}, witness size {len(witness)}, all {len(group)} permutations covered, "
          f"all {len(witness)} single deletions rejected")


if __name__ == "__main__":
    for prime, indices in WITNESSES.items():
        check(prime, indices)
