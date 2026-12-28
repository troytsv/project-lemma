"""Read back the literal lower constructions as sets of people.

The callable checks original-object witnesses and specific failed constructions.
It does not use those failures to infer upper bounds.
"""

import re
from hashlib import sha256
from itertools import combinations
from pathlib import Path


LABELS = range(16)
CORRECTED_RESIDUES = {3, 7, 8, 9, 12, 13, 14, 18, 19, 23, 24, 25}
BOUNDARIES = {3: 9, 7: 23, 8: 26, 12: 40, 13: 44, 19: 64, 21: 72, 24: 81, 40: 136}


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def read_data(source):
    lists = {}
    names = ["packet", "special", *(f"seed{k}" for k in range(3, 30))]
    for name in names:
        matches = re.findall(rf"^def {name} : List Nat := \[(.*?)\]", source, re.M | re.S)
        require(len(matches) == 1, f"missing or ambiguous literal {name}")
        tokens = [token.strip() for token in matches[0].split(",")]
        require(all(re.fullmatch(r"0x[0-9a-fA-F]+", token) for token in tokens), name)
        nums = tuple(int(token, 16) for token in tokens)
        require(all(0 < num < 1 << 16 for num in nums), f"invalid memberships in {name}")
        lists[name] = nums

    cases = re.findall(r"^def seed : Nat → List Nat\n((?:  \| [^\n]+\n)+)", source, re.M)
    expected = [f"  | {k} => seed{k}" for k in range(3, 30)] + ["  | _ => []"]
    require(len(cases) == 1 and cases[0].splitlines() == expected, "seed dispatch")
    return lists


def realize(masks, first=0):
    blocks = [set() for _ in LABELS]
    for person, mask in enumerate(masks, first):
        for slot in LABELS:
            if (mask >> slot) & 1:
                blocks[slot].add(person)
    return tuple(frozenset(block) for block in blocks)


def uncovered(people, blocks):
    missing = set(combinations(sorted(people), 2))
    for block in blocks:
        missing.difference_update(combinations(sorted(block), 2))
    return missing


def check_indexed(people, blocks, k, case):
    require(len(blocks) == 16, (case, "indexed slots"))
    require(all(block <= people and len(block) <= k for block in blocks), (case, "capacity or ID"))
    missing = uncovered(people, blocks)
    require(not missing, (case, "uncovered pair", min(missing) if missing else None))


def pad_distinct(people, blocks, k):
    if len(people) < k:
        raise ValueError("a full block cannot fit on this population")
    return frozenset(
        block | frozenset(sorted(people - block)[:k - len(block)]) for block in blocks
    )


def check_witness(masks, k, v, first=0):
    require(len(masks) == v, (k, v, "population"))
    people = frozenset(range(first, first + v))
    blocks = realize(masks, first)
    check_indexed(people, blocks, k, (k, v, first))
    distinct = pad_distinct(people, blocks, k)
    require(len(distinct) <= 16 and all(len(block) == k for block in distinct), (k, v, "full"))
    require(all(any(block <= larger for larger in distinct) for block in blocks), (k, v, "padding"))
    # Reverse the conversion by listing each block once and filling unused slots.
    indexed_again = tuple(distinct) + (frozenset(),) * (16 - len(distinct))
    check_indexed(people, indexed_again, k, (k, v, first, "reverse padding"))
    return len(distinct)


def ordinary(k):
    return (31 * k) // 9 - (k % 27 in CORRECTED_RESIDUES)


def constructions(data):
    packet = data["packet"]
    require(len(packet) == 93 and {len(block) for block in realize(packet)} == {27}, "packet loads")
    tested = {}
    for base in range(3, 30):
        seed = data[f"seed{base}"]
        for copies in range(3):
            k = base + 27 * copies
            v = ordinary(k)
            require(v == ordinary(base) + 93 * copies, (k, "ordinary period"))
            tested[k] = check_witness(seed + packet * copies, k, v)
    # These covers include seed–packet and packet–packet pairs at distinct IDs.
    # Further copies add the same load and introduce only these same pair types.
    tested[13] = check_witness(data["special"], 13, 44)
    for k, v in BOUNDARIES.items():
        copies, remainder = divmod(k - 3, 27)
        masks = data["special"] if k == 13 else data[f"seed{remainder + 3}"] + packet * copies
        require(tested[k] == check_witness(masks, k, v, first=1), (k, "shifted IDs"))
    return tested


def adversaries(data):
    seven = data["seed7"]
    require(7 * 24 == 24 * 7 and 7 % 21 != 0 and len(seven) == 23, "24/7 at k=7")
    require(7 * 72 == 24 * 21 and 21 % 21 == 0 and len(data["seed21"]) == 72, "24/7 at k=21")
    require(5 * 72 - 16 * 21 == 6 * ((4 * 21 - 72) // 3), "seven-type boundary at k=21")

    at24 = realize(data["seed24"])
    below = [(65, 19), (82, 24), (137, 40)]
    require([12 * v - 41 * k for v, k in below] == [1, 0, 4], "41/12 comparisons")
    require(all(7 * v < 24 * k for v, k in below), "three cases strictly below 24/7")
    ghost_pairs = uncovered(frozenset(range(82)), at24)
    require(ghost_pairs == {(person, 81) for person in range(81)}, "82 needs another person")

    special = data["special"]
    packet = data["packet"]
    naive = realize(special + packet)
    require(len(special + packet) == 137 and all(len(block) <= 40 for block in naive), "bad append load")
    naive_missing = uncovered(frozenset(range(137)), naive)
    require(len(naive_missing) == 687 and (0, 93) in naive_missing, "bad append coverage")
    require(len(data["seed13"] + packet) == 136, "ordinary append population")

    at8 = list(realize(data["seed8"]))
    require({slot for slot, block in enumerate(at8) if 0 in block} == {0, 3, 6, 9}, "known ID 0")
    at8[0] = at8[0] - {0}
    erased = uncovered(frozenset(range(26)), at8)
    require(len(erased) == 6 and (0, 1) in erased, "lost incidence")

    extended = data["seed27"] + packet * 2
    require(len(extended) == 279 and max(map(max, realize(extended))) == 278, "untrimmed board has one extra ID")
    require(not all(b <= frozenset(range(278)) for b in realize(extended)), "reject untrimmed board")
    masks = extended[:-1]
    at81 = realize(masks)
    check_indexed(frozenset(range(278)), at81, 81, "second append with slack")
    slack = [slot for slot, block in enumerate(at81) if len(block) < 81]
    require(len(slack) == 6, "valid indexed cover with slack")
    require(masks[0] == masks[9] and any({0, 9} <= block for block in at81), "equal masks, distinct IDs")
    first_people = frozenset(masks.index(mask) for mask in set(masks))
    merged = tuple(block & first_people for block in at81)
    require((0, 9) in uncovered(frozenset(range(278)), merged), "wrongly merged people")

    empty = (frozenset(),) * 16
    for v in (0, 1):
        check_indexed(frozenset(range(v)), empty, 3, (v, "vacuous pairs"))
    two = frozenset(range(2))
    check_indexed(two, (two,) + empty[1:], 3, "population below block size")
    try:
        pad_distinct(two, (two,) + empty[1:], 3)
    except ValueError:
        pass
    else:
        raise AssertionError("illegal full block on two people")
    three = frozenset(range(3))
    repeated = (three,) * 16
    check_indexed(three, repeated, 3, "repeated indexed slots")
    require(len(set(repeated)) == 1, "the repeated full blocks are not sixteen distinct blocks")
    require(pad_distinct(three, repeated, 3) == {three}, "one full block suffices")

    return {
        "naive_append_missing": len(naive_missing),
        "naive_append_pair": (0, 93),
        "removed_incidence_missing": len(erased),
        "equality_41_over_12_phantom_missing": len(ghost_pairs),
        "slack_slots_at_81": slack,
        "people_with_equal_masks": (0, 9),
        "population_three_full_blocks": 1,
    }


def verify(path: Path):
    """Return JSON-compatible evidence, raising AssertionError on failed checks."""
    original = path.read_bytes()
    data = read_data(original.decode("utf-8").replace("\r\n", "\n"))
    tested = constructions(data)
    require(len(tested) == 81, "27 bases and two ordinary extensions per base")
    return {
        "input_sha256": sha256(original).hexdigest(),
        "ordinary_constructions": len(tested),
        "exceptional_constructions": 1,
        "shifted_id_controls": len(BOUNDARIES),
        "distinct_full_counts_at_boundaries": {k: tested[k] for k in BOUNDARIES},
        "adverse_controls": adversaries(data),
    }
