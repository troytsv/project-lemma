"""Test the 24 elements in the faithful action on the regular 121-gon."""
from collections import Counter


def polygon(n):
    rotations = [tuple((x + i) % n for x in range(n)) for i in range(n)]
    reflections = [tuple((-x - i) % n for x in range(n)) for i in range(n)]
    return rotations, reflections


def compose(left, right):
    return tuple(left[x] for x in right)


def multiplicities(group, witness):
    # g = a b^-1 exactly when g b is the selected element a.
    return [sum(compose(g, b) in witness for b in witness) for g in group]


def main():
    rotations, reflections = polygon(121)
    group = rotations + reflections
    labels = [4, 22, 23, 28, 31, 35, 43, 57, 63, 73, 79, 80, 82]
    witness = frozenset(rotations[::11] + [reflections[j] for j in labels])
    if len(set(group)) != 242 or len(witness) != 24 or set(rotations) & witness != set(rotations[::11]):
        raise ValueError("incorrect polygon group, witness size or rotational fibre")
    counts = multiplicities(group, witness)
    if min(counts) < 1 or sum(counts) != 24**2:
        raise ValueError("a group element is missing or ordered-pair count differs")
    # Right translation preserves every quotient and moves the rotational fibre.
    translate = frozenset(compose(b, rotations[1]) for b in witness)
    if set(rotations) & translate != set(rotations[1::11]) or multiplicities(group, translate) != counts:
        raise ValueError("right-translation control failed")
    for i, b in enumerate(sorted(witness)):
        if min(multiplicities(group, witness - {b})) > 0:
            raise ValueError(f"deletion {i} unexpectedly preserved coverage")
    print("PASS 24 distinct elements cover all 242 polygon symmetries, with 576 ordered pairs")
    print("quotient multiplicity histogram:", dict(sorted(Counter(counts).items())))
    print("PASS translated coset and 24 single-deletion controls")


if __name__ == "__main__":
    main()
