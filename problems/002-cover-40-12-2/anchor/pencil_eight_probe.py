"""Bounded necessary-condition search for a four-ray pencil with a doubled word."""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from time import process_time


WORDS = tuple(product(range(3), repeat=4))
MARK = WORDS[0]


def agreement(left, right):
    return sum(a == b for a, b in zip(left, right))


def petal_mask(word):
    return sum(1 << (3 * ray + symbol) for ray, symbol in enumerate(word))


WORD_MASKS = tuple(map(petal_mask, WORDS))
NEIGHBORS = tuple(
    sum(1 << j for j, other in enumerate(WORDS) if agreement(word, other) in (1, 2))
    for word in WORDS
)
COSTS = tuple(
    sum(1 << j for j, other in enumerate(WORDS) if agreement(word, other) == 2)
    for word in WORDS
)
COSTLY = COSTS[0]


def word_families(counts, check_time, picked=(0,), available=NEIGHBORS[0], mark_room=2):
    check_time()
    if len(picked) in (7, 8):
        counts[len(picked)]["word_families"] += 1
        yield picked
    if len(picked) == 8:
        return
    if mark_room == 0:
        available &= ~COSTLY
    while available and available.bit_count() + len(picked) >= 7:
        bit = available & -available
        available ^= bit
        nxt = bit.bit_length() - 1
        yield from word_families(
            counts, check_time, (*picked, nxt), available & NEIGHBORS[nxt],
            mark_room - bool(bit & COSTLY),
        )


def center_candidates():
    return tuple(
        (
            sum(1 << column for column in petals) | spare,
            tuple(sum(column // 3 == ray for column in petals) for ray in range(4)),
        )
        for degree in (2, 3)
        for petals in combinations(range(12), degree)
        for spare in ((1 << 12, 1 << 13) if degree == 2 else (0,))
    )


CENTERS = center_candidates()
HIT = tuple(
    sum(1 << i for i, (mask, _) in enumerate(CENTERS) if (mask & word).bit_count() > 0)
    for word in WORD_MASKS
)
EXACT_HIT = tuple(
    sum(1 << i for i, (mask, _) in enumerate(CENTERS) if (mask & word).bit_count() == 1)
    for word in WORD_MASKS
)


def residual_word_budgets(family):
    selected = sum(1 << i for i in family)
    return (2 - (COSTLY & selected).bit_count(), *(
        5 - (COSTS[i] & selected).bit_count() - (COSTS[i] & 1)
        for i in family[1:]
    ))


def center_witness(family, word_room, anchors, all_low, check_time):
    """Return one surviving low-center tuple or the filter that excluded the family."""
    needed = 12 - sum(anchors) - (not all_low)
    rays = tuple(5 - 3 * (m - 1) for m in anchors)
    words = tuple(WORD_MASKS[i] for i in family)
    multiplicity = (2, *([1] * (len(words) - 1)))
    hits_by_word = EXACT_HIT if all_low else HIT
    available = (1 << len(CENTERS)) - 1
    for i in family:
        available &= hits_by_word[i]
    options = []
    while available:
        bit = available & -available
        available ^= bit
        mask, uses = CENTERS[bit.bit_length() - 1]
        if any(u > r for u, r in zip(uses, rays)):
            continue
        hits = tuple((mask & word).bit_count() for word in words)
        cost = tuple(h - 1 for h in hits)
        room = 5 - sum(m * u for m, u in zip(anchors, uses)) - sum(
            m * c for m, c in zip(multiplicity, cost)
        )
        if room >= 0 and all(c <= r for c, r in zip(cost, word_room)):
            options.append((mask, uses, cost, room))
    if not options:
        return "no_candidates"

    def choose(start, selected, available_rays, available_words, selected_room):
        check_time()
        remaining = needed - len(selected)
        capacity = sum(available_rays)
        if capacity < 2 * remaining or (all_low and capacity > 3 * remaining):
            return None
        if remaining == 0:
            if all_low and (capacity or any(selected_room)):
                return None
            return selected
        for idx in range(start, len(options)):
            mask, uses, cost, room = options[idx]
            if any(u > r for u, r in zip(uses, available_rays)):
                continue
            if any(c > r for c, r in zip(cost, available_words)):
                continue
            overlaps = tuple((mask & other).bit_count() for other in selected)
            if sum(overlaps) > room or any(o > r for o, r in zip(overlaps, selected_room)):
                continue
            witness = choose(
                idx, (*selected, mask), tuple(r - u for r, u in zip(available_rays, uses)),
                tuple(r - c for r, c in zip(available_words, cost)),
                (*tuple(r - o for r, o in zip(selected_room, overlaps)), room - sum(overlaps)),
            )
            if witness is not None:
                return witness
        return None

    result = choose(0, (), rays, word_room, ())
    return "no_multiset" if result is None else result


def controls():
    counts = {n: Counter() for n in (7, 8)}
    ignore_time = lambda: None
    seed = (
        (0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 2), (0, 1, 2, 1),
        (0, 2, 1, 2), (1, 0, 2, 2), (1, 1, 1, 0), (1, 2, 0, 1),
        (2, 0, 0, 2), (2, 2, 1, 0), (2, 2, 2, 0),
    )
    labels = tuple(sorted(WORDS.index(w) for w in seed[1:]))
    expected = {
        (0, *rest)
        for n in (6, 7)
        for rest in combinations(labels, n)
        if all(agreement(WORDS[i], WORDS[j]) in (1, 2) for i, j in combinations((0, *rest), 2))
        and sum(agreement(MARK, WORDS[i]) == 2 for i in rest) <= 2
    }
    selected = sum(1 << i for i in labels)
    observed = list(word_families(counts, ignore_time, available=NEIGHBORS[0] & selected))
    assert {len(family) for family in expected} == {7, 8}
    assert len(observed) == len(expected) and set(observed) == expected
    tail = (0, *labels[:6])
    assert list(word_families(counts, ignore_time, picked=tail, available=0)) == [tail]
    assert list(word_families(counts, ignore_time, available=0)) == []
    for family in expected:
        reference = tuple(
            5 - 3 * (i == 0) - sum(
                (2 if j == 0 else 1) * (agreement(WORDS[i], WORDS[j]) - 1)
                for j in family if j != i
            )
            for i in family
        )
        assert residual_word_budgets(family) == reference
    return {"tiny_brute_force_families": dict(Counter(map(len, expected))), "empty_tail": "passed",
            "index_uniqueness": "passed", "word_budget": "passed"}


def run(seconds):
    start = process_time()
    counts = {n: Counter() for n in (7, 8)}
    layouts = {}
    samples = {}
    complete = False
    words_complete = False

    def check_time():
        if process_time() - start >= seconds:
            raise TimeoutError

    try:
        checks = {7: [], 8: []}
        for words in word_families(counts, check_time):
            assert words[0] == 0 and words[-1] < len(WORDS)
            assert all(i < j for i, j in zip(words, words[1:]))
            n = len(words)
            room = residual_word_budgets(words)
            if min(room) < 0:
                counts[n]["word_budget"] += 1
                continue
            checks[n].append((words, room))
            counts[n]["center_candidates"] += 1
        words_complete = True
        for n, pool in checks.items():
            for words, room in pool:
                for d in range(1, 4):
                    anchors = (2,) * d + (1,) * (4 - d)
                    for all_low in (True,) if n == 7 else (True, False):
                        key = f"{n}_words_{d}_doubled_rays_{12 if all_low else 11}_low_centers"
                        count = layouts.setdefault(key, Counter())
                        result = center_witness(words, room, anchors, all_low, check_time)
                        count["checked"] += 1
                        if isinstance(result, tuple):
                            count["survives"] += 1
                            samples.setdefault(key, {"words": [WORDS[i] for i in words],
                                                     "residual_center_masks_without_center": result})
                        else:
                            count[result] += 1
        complete = True
    except TimeoutError:
        pass
    return {"completed": complete, "word_enumeration_completed": words_complete,
            "cpu_seconds": round(process_time() - start, 3),
            "word_counts": counts, "layouts": layouts, "surviving_samples": samples}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=float, default=40)
    args = parser.parse_args()
    if not 0 < args.seconds <= 44:
        parser.error("--seconds must be positive and at most 44")
    checks = controls()
    print(json.dumps({"controls": checks, **run(args.seconds)}, indent=2))
