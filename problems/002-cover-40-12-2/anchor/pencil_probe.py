"""Bounded split of the marked common-pencil packing by its center rows."""

from collections import Counter
from argparse import ArgumentParser
from itertools import combinations, permutations, product
from json import dumps
from time import process_time


CORE = (15, 113, 897, 7169)
MARK = 1170
PETALS = tuple(tuple(i for i in range(1, 13) if m >> i & 1) for m in CORE)
MARKED = tuple(next(i for i in p if MARK >> i & 1) for p in PETALS)
SYMBOLS = tuple((a, *[i for i in p if i != a]) for a, p in zip(MARKED, PETALS))
WORDS = tuple(sorted(sum(1 << i for i in row) for row in product(*PETALS)))
START = process_time()
CONTROL = (1170, 8199, 8241, 16769, 19457, 1172, 1314, 2210, 2322, 2324, 2212, 1316)


class SurvivingPacking(Exception):
    pass


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1, bit
        bits ^= bit


def extra(a, b):
    return (a & b).bit_count() - 1


def cannot_pay(need, charges, room):
    counts = Counter(charges)
    beyond_free = max(0, need - counts[0])
    return beyond_free + max(0, beyond_free - counts[1]) > room


def permutations_fixing_mark():
    for petals in permutations(range(4)):
        for switches in product(range(2), repeat=5):
            p = list(range(15))
            for k, target in enumerate(petals):
                for i, block in enumerate(SYMBOLS[k]):
                    p[block] = SYMBOLS[target][3 - i if i and switches[k] else i]
            if switches[4]:
                p[13], p[14] = 14, 13
            yield tuple(p)


def remap(mask, permutation):
    return sum(1 << permutation[i] for i, _ in indices(mask))


def physical(rows):
    all_rows = (*CORE, *CORE, *rows)
    distinct = (*CORE, *rows)
    for x, y in combinations(distinct, 2):
        common = x & y
        if common.bit_count() != 3:
            continue
        difference = x ^ y
        if any(w & difference == difference for w in all_rows):
            return False
        pivot_count = sum(w & common == common for w in all_rows)
        if any(sum(w & b != 0 for w in all_rows) + 2 * pivot_count > 8 for _, b in indices(difference)):
            return False
    return True


def pack_words(fixed, goal, word_pool, allowances, stats, check):
    """Check the word subproblem after setting the entire center family."""
    words = [w for w in word_pool if sum(extra(w, x) for x in fixed) <= 5]
    remaining = [5 - sum(extra(w, x) for x in fixed) for w in words]
    compatible = [[extra(a, b) for b in words] for a in words]
    loads = [[extra(w, x) for w in words] for x in fixed]
    neighbors = [sum(1 << j for j, e in enumerate(row) if i != j and 0 <= e <= min(remaining[i], remaining[j])
                     and all(costs[i] + costs[j] <= room for costs, room in zip(loads, allowances)))
                 for i, row in enumerate(compatible)]

    def visit(pool, chosen, ranks, rooms, need):
        stats['word_nodes'] += 1
        if stats['word_nodes'] & 1023 == 0 and process_time() - START > 80:
            raise TimeoutError
        if not check((*fixed, *(words[i] for i in chosen))):
            stats['physical_prunes'] += 1
            return None
        if need == 0:
            return [words[i] for i in chosen]
        if pool.bit_count() < need:
            return None
        for costs, room in zip(loads, rooms):
            if cannot_pay(need, (costs[i] for i, _ in indices(pool)), room):
                return None
        for i in chosen:
            if cannot_pay(need, (compatible[i][j] for j, _ in indices(pool)), ranks[i]):
                return None
        # Any proper coloring bounds a clique, including unions of its first classes.
        uncovered = pool
        classes = []
        while uncovered:
            members = []
            independent = uncovered
            while independent:
                j, bit = next(indices(independent))
                uncovered ^= bit
                independent &= uncovered & ~neighbors[j]
                members.append((j, bit))
            classes.append(members)
        if len(classes) < need:
            stats['color_prunes'] += 1
            return None
        order = (member for members in reversed(classes[need - 1:]) for member in reversed(members))
        for j, bit in order:
            pool ^= bit
            if pool.bit_count() < need - 1:
                return None
            next_rooms = [room - charge[j] for charge, room in zip(loads, rooms)]
            if min(next_rooms) < 0:
                continue
            new_ranks = ranks.copy()
            new_pool = 0
            for k, candidate in indices(pool & neighbors[j]):
                overlap = compatible[j][k]
                if overlap > min(ranks[j], ranks[k]):
                    continue
                if any(costs[k] > room for costs, room in zip(loads, next_rooms)):
                    continue
                new_ranks[k] -= overlap
                new_pool |= candidate
            for i in chosen:
                new_ranks[i] -= compatible[i][j]
                if new_ranks[i] < 0:
                    break
            else:
                new_pool = sum(candidate for k, candidate in indices(new_pool)
                               if all(compatible[i][k] <= new_ranks[i] for i in chosen))
                new_ranks[j] = ranks[j]
                result = visit(new_pool, (*chosen, j), new_ranks, next_rooms, need - 1)
                if result is not None:
                    return result
        return None

    return visit((1 << len(words)) - 1, (), remaining, allowances, goal)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--split-mark', action='store_true')
    parser.add_argument('--no-symmetry', action='store_true')
    parser.add_argument('--relaxed', action='store_true')
    args = parser.parse_args()
    check = (lambda _: True) if args.relaxed else physical
    stats = Counter()
    base = [w for w in WORDS if w != MARK and w & MARK]
    automorphisms = (tuple(range(15)),) if args.no_symmetry else tuple(permutations_fixing_mark())
    # One petal symbol would force eight or more words to be a dictator.
    # With n≥8, the remaining three columns use at least 21 unordered repeats
    # already on any eight words, above the 20 available.
    centers = [1 | a | b | f for a, b in combinations((1 << i for i in range(1, 13)), 2)
               for f in (1 << 13, 1 << 14) if (a | b) & MARK]
    actions = [dict((x, remap(x, p)) for x in centers) for p in automorphisms]
    word_actions = {id(action): dict((x, remap(x, p)) for x in base) for action, p in zip(actions, automorphisms)}
    classified = []

    def split_mark(fixed, pool, goal, rooms, group):
        simple = {w for w in pool if extra(w, MARK) == 0}
        costly = set(pool) - simple

        def visit(fixed, simple, live, need, rooms, group):
            stats['mark_nodes'] += 1
            if not check(fixed):
                stats['physical_prunes'] += 1
                return None
            if len(simple | live) < need:
                return None
            if len(simple) >= need:
                result = pack_words(fixed, need, sorted(simple), rooms, stats, check)
                if result is not None:
                    return [*fixed, *result]
            if any(cannot_pay(need, (extra(x, f) for x in simple | live), room) for f, room in zip(fixed, rooms)):
                return None
            while live:
                x = min(live)
                # Inclusion fixes x but may retain other members of its old orbit.
                yes = live - {x}
                live -= {word_actions[id(g)][x] for g in group}
                costs = [extra(f, x) for f in fixed]
                next_rooms = [room - charge for room, charge in zip(rooms, costs)]
                mine = 5 - sum(costs)
                if min(mine, *next_rooms) < 0:
                    continue
                def stays(w):
                    return 0 <= extra(w, x) <= mine and all(extra(w, f) <= room for f, room in zip(fixed, next_rooms))
                result = visit((*fixed, x), {w for w in simple if stays(w)}, {w for w in yes if stays(w)}, need - 1,
                               [*next_rooms, mine], [g for g in group if word_actions[id(g)][x] == x])
                if result is not None:
                    return result
            return None

        return visit(fixed, simple, costly, goal, rooms, group)

    def visit_center(rows, tail, group, mark_room, core_rooms, center_rooms):
        stats['center_nodes'] += 1
        if process_time() - START > 80:
            raise TimeoutError
        if not check((MARK, *rows)):
            stats['physical_prunes'] += 1
            return
        pool = [w for w in base if all(w & x for x in rows)
                and all(extra(w, x) <= r for x, r in zip(rows, center_rooms))]
        goal = 11 - len(rows)
        if len(pool) < 7:
            stats['small_center_pool'] += 1
            return
        if sum(extra(w, MARK) == 0 for w in pool) + mark_room >= goal and len(pool) >= goal:
            if args.split_mark:
                result = split_mark((MARK, *rows), pool, goal, [mark_room, *center_rooms], group)
            else:
                result = pack_words((MARK, *rows), goal, pool, [mark_room, *center_rooms], stats, check)
            if not args.no_symmetry:
                classified.append([list(rows), len(pool)])
            if result:
                raise SurvivingPacking(result)
        if len(rows) == 4:
            return
        live = set(tail)
        while live:
            x = min(live)
            # Inclusion fixes x but may retain other members of its old orbit.
            yes = live - {x}
            orbit = {g[x] for g in group}
            live -= orbit
            c = [room - extra(x, t) for room, t in zip(core_rooms, CORE)]
            r = [room - extra(x, t) for room, t in zip(center_rooms, rows)]
            mark = mark_room - extra(x, MARK)
            mine = 1 - sum(extra(x, t) for t in (MARK, *rows))
            if min([mark, mine, *c, *r]) < 0:
                continue
            visit_center((*rows, x), yes, [g for g in group if g[x] == x], mark, c, [*r, mine])

    try:
        visit_center((), centers, actions, 5, [2] * 4, [])
        status = 'excluded'
        witness = None
    except TimeoutError:
        status = 'timeout'
        witness = None
    except SurvivingPacking as found:
        status = 'packing relaxation survived'
        witness = found.args[0]
    if args.relaxed and args.split_mark:
        assert witness is not None and set(witness) == set(CONTROL) and not physical(witness)
    print(dumps(dict(status=status, core=CORE, mark=MARK, flags=vars(args), witness=witness,
                     counts=stats, classified=classified,
                     cpu_seconds=process_time() - START), indent=2))


if __name__ == '__main__':
    main()
