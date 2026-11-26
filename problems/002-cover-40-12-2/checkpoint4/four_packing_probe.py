"""Bounded bitset probe for the exact-four doubled-core cases."""

import argparse
import json
from itertools import combinations, permutations
from time import process_time


CORES = (
    (15, 113, 897, 7169),
    (51, 197, 777, 1038),
    (71, 153, 298, 564),
)
MASKS = tuple(sorted(sum(1 << i for i in support) for support in combinations(range(15), 4)))
COORDS = {m: tuple(i for i in range(15) if m >> i & 1) for m in MASKS}
COLORS = {m: sum(1 << (2 * i) for i in COORDS[m]) for m in MASKS}


class CpuLimit(Exception):
    pass


def bits(m):
    while m:
        bit = m & -m
        yield bit.bit_length() - 1, bit
        m ^= bit


def refine(cells, mask):
    return tuple(
        side
        for cell in cells
        for side in (cell & mask, cell & ~mask)
        if side.bit_count() > 1
    )


def root_representatives(core, pool, marked=()):
    """Permute doubled rows while fixing each marked singleton."""
    rows = tuple(core) + tuple(marked)
    cells = [0] * (1 << len(rows))
    for i in range(15):
        signature = sum((row >> i & 1) << j for j, row in enumerate(rows))
        cells[signature] |= 1 << i
    sizes = tuple(cell.bit_count() for cell in cells)
    starts = []
    for cell in cells:
        chain = [0]
        for _, bit in bits(cell):
            chain.append(chain[-1] | bit)
        starts.append(chain)
    allowed = []
    d = len(core)
    for permutation in permutations(range(d)):
        mapping = tuple((sig & ~((1 << d) - 1)) | sum((sig >> j & 1) << permutation[j] for j in range(d))
                        for sig in range(len(cells)))
        if all(sizes[sig] == sizes[target] for sig, target in enumerate(mapping)):
            allowed.append(mapping)
    canonical = 0
    for j, mask in enumerate(pool):
        counts = tuple((mask & cell).bit_count() for cell in cells)
        if all(mask <= sum(starts[t][n] for t, n in zip(mapping, counts)) for mapping in allowed):
            canonical |= 1 << j
    return canonical, len(allowed)


def search(core, deadline, trade, color, stronger, marked=(), seven_copy=False):
    d = len(core)
    if seven_copy:
        rays = {113, 897, 7169}
        if not ((set(core) == rays and set(marked) == {15, 1170}) or
                (set(core) == rays | {1170} and set(marked) == {15})):
            raise ValueError("seven-copy bounds require the marked normalized pencil")
    petals = sum(1 << i for i in range(1, 13))
    target = 20 - 2*d - len(marked)
    if trade and d < 4:
        raise ValueError("two-for-two trade pruning in this probe is justified only at four doubles")
    fixed_cells = (32767,)
    initial = tuple(core) + tuple(marked)
    for m in initial:
        fixed_cells = refine(fixed_cells, m)
    rows = list(initial)
    if any((m & t).bit_count() != 1 for m,t in combinations(initial, 2)):
        raise ValueError("the prescribed rows must form a linear family")
    spare = [2] * len(core) + [5] * len(marked)
    paired = [False] * len(initial)
    degrees = [2 * sum(m >> i & 1 for m in core) + sum(m >> i & 1 for m in marked) for i in range(15)]
    limits = [12] * 15
    trades = set()
    nodes = color_prunes = anchor_prunes = load_prunes = trade_prunes = 0

    def root_room(m):
        if seven_copy and m & 1 and (m & petals).bit_count() < 2:
            return -1
        hits = tuple((m & t).bit_count() for t in core)
        if min(hits) == 0 or any(m & t == 0 for t in marked):
            return -1
        return 5 - 2 * (sum(hits) - len(core)) - sum((m & t).bit_count()-1 for t in marked)

    pool = tuple(m for m in MASKS if m not in initial and root_room(m) >= 0)
    one = tuple(1 << j for j in range(len(pool)))
    root_mask, row_auts = root_representatives(core, pool, marked) if stronger else ((1 << len(pool)) - 1, 1)
    coord_set = tuple(sum(one[j] for j, m in enumerate(pool) if m >> i & 1) for i in range(15))
    exceptional_centers = sum(one[j] for j, m in enumerate(pool)
                              if m & 1 and (m & petals).bit_count() == 3) if seven_copy else 0
    e0 = {m: sum(one[j] for j, t in enumerate(pool) if (m & t).bit_count() == 1) for m in (*initial, *pool)}
    e1 = {m: sum(one[j] for j, t in enumerate(pool) if (m & t).bit_count() == 2) for m in (*initial, *pool)}
    e2 = {m: sum(one[j] for j, t in enumerate(pool) if (m & t).bit_count() == 3) for m in (*initial, *pool)}
    under = {m: (e0[m], e0[m] | e1[m], e0[m] | e1[m] | e2[m]) for m in (*initial, *pool)}
    layers = [sum(one[j] for j, m in enumerate(pool) if root_room(m) == r) for r in range(6)]
    clean = (1 << len(pool)) - 1
    for t in core:
        clean &= e0[t]
    graph = under
    if stronger:
        graph = {}
        for m in pool:
            adjacency = under[m][min(2, root_room(m))]
            for t in core:
                adjacency &= under[t][3 - (m & t).bit_count()]
            adjacency &= e0[m] | (e1[m] & ~(layers[0])) | (e2[m] & ~(layers[0] | layers[1]))
            graph[m] = (0, 0, adjacency)

    def greedy_color_cap(candidates, need):
        for _ in range(need - 1):
            independent = candidates
            while independent:
                bit = independent & -independent
                index = bit.bit_length() - 1
                candidates ^= bit
                independent &= candidates & ~graph[pool[index]][2]
            if not candidates:
                return True
        return False

    def visit(parts, need, cells):
        nonlocal nodes, color_prunes, anchor_prunes, load_prunes, trade_prunes
        nodes += 1
        if nodes & 255 == 0 and process_time() >= deadline:
            raise CpuLimit
        if need == 0:
            return tuple(rows)
        available = 0
        for layer in parts:
            available |= layer
        count = available.bit_count()
        if count < need:
            return None
        if seven_copy and degrees[0] + min(need, (available & coord_set[0]).bit_count()) < 15 - d:
            return None
        if (available & clean).bit_count() + sum(spare[:d]) < need or any(
            (available & e0[t]).bit_count() + room < need for t, room in zip(rows, spare)
        ):
            anchor_prunes += 1
            return None
        if color and 3 <= need and count <= 3 * need and greedy_color_cap(available, need):
            color_prunes += 1
            return None
        canonical = available & root_mask if need == target else available
        for cell in cells:
            coords = tuple(i for i, _ in bits(cell))
            for i, j in zip(coords, coords[1:]):
                canonical &= ~coord_set[j] | coord_set[i]
        for index, bit in bits(canonical):
            tail = available & -(bit << 1)
            if tail.bit_count() < need - 1:
                break
            m = pool[index]
            if bit & exceptional_centers:
                tail &= ~exceptional_centers
            mine = next(r for r in range(6) if bit & parts[r])
            partners = [i for i, t in enumerate(rows) if (m & t).bit_count() == 3]
            if len(partners) > 1 or (partners and paired[partners[0]]):
                continue
            for i in COORDS[m]:
                degrees[i] += 1
            update = None
            if partners:
                partner = partners[0]
                t = rows[partner]
                left = (m & ~t).bit_length() - 1
                right = (t & ~m).bit_length() - 1
                bound = 2 if partner < d else 4
                union = (1 << left) | (1 << right)
                if degrees[left] > bound or degrees[right] > bound or any(x & union == union for x in rows):
                    for i in COORDS[m]:
                        degrees[i] -= 1
                    load_prunes += 1
                    continue
                update = (partner, left, right, limits[left], limits[right])
                paired[partner] = True
                limits[left] = min(limits[left], bound)
                limits[right] = min(limits[right], bound)
                tail &= ~(coord_set[left] & coord_set[right]) & ~e2[t]
            if update is not None:
                _, left, right, _, _ = update
                if degrees[left] == limits[left]:
                    tail &= ~coord_set[left]
                if degrees[right] == limits[right]:
                    tail &= ~coord_set[right]
            for i in COORDS[m]:
                if degrees[i] == limits[i]:
                    tail &= ~coord_set[i]
            new_trade = tuple(COLORS[m] + COLORS[t] for t in rows[d:]) if trade else ()
            if any(code in trades for code in new_trade):
                trade_prunes += 1
                result = None
            else:
                changes = [(m & t).bit_count() - 1 for t in rows]
                for j, e in enumerate(changes):
                    if e:
                        spare[j] -= e
                        tail &= under[rows[j]][min(2, spare[j])]
                next_layers = [0] * 6
                for room, layer in enumerate(parts):
                    next_layers[room] |= layer & tail & e0[m]
                    if mine >= 1 and room >= 1:
                        next_layers[room - 1] |= layer & tail & e1[m]
                    if mine >= 2 and room >= 2 and not partners:
                        next_layers[room - 2] |= layer & tail & e2[m]
                trades.update(new_trade)
                rows.append(m)
                spare.append(mine)
                paired.append(bool(partners))
                result = visit(next_layers, need - 1, refine(cells, m))
                paired.pop()
                spare.pop()
                rows.pop()
                trades.difference_update(new_trade)
                for j, e in enumerate(changes):
                    spare[j] += e
            for i in COORDS[m]:
                degrees[i] -= 1
            if update is not None:
                partner, left, right, lcap, rcap = update
                paired[partner] = False
                limits[left] = lcap
                limits[right] = rcap
            if result is not None:
                return result
        return None

    try:
        found = visit(layers, target, fixed_cells)
        status = "excluded" if found is None else "survived"
    except CpuLimit:
        status, found = "cpu-limit", None
    return dict(status=status, found=found, candidates=len(pool), nodes=nodes, colorPrunes=color_prunes,
                anchorPrunes=anchor_prunes, loadPrunes=load_prunes, tradePrunes=trade_prunes,
                rootRepresentatives=root_mask.bit_count(), coreAutomorphisms=row_auts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=float, default=24)
    parser.add_argument("--case", type=int, choices=(1, 2, 3))
    parser.add_argument("--marked-layout", type=int, choices=range(1,7),
                        help="Fix the singleton in one of the six verified marked-four layouts")
    parser.add_argument("--trade", action="store_true",
                        help="Reject balanced two-for-two singleton trades using the full five-type bound")
    parser.add_argument("--stronger", action="store_true",
                        help="Use setwise core symmetry at the root and a stronger coloring graph")
    parser.add_argument("--no-color", action="store_true")
    parser.add_argument("--seven-copy", type=int, choices=(3, 4),
                        help="Use the pencil's center population and one-incidence budget at this doubled count")
    args = parser.parse_args()
    start = process_time()
    if args.seven_copy:
        if args.case or args.marked_layout:
            parser.error("select the seven-copy layout or a catalogue case")
        core = (113, 897, 7169) if args.seven_copy == 3 else (113, 897, 1170, 7169)
        marked = (15, 1170) if args.seven_copy == 3 else (15,)
        result = search(core, start + args.seconds, args.trade, not args.no_color,
                        args.stronger, marked, seven_copy=True)
        print(json.dumps(dict(doubles=args.seven_copy, **result, cpu=process_time() - start)))
        return
    if args.marked_layout:
        from four_colored_catalogue import colored_tables
        if args.case is not None:
            parser.error("select a case or a marked layout")
        row = colored_tables()[1][args.marked_layout-1]
        result = search(row[:4], start+args.seconds, args.trade, not args.no_color, args.stronger, row[4:])
        print(json.dumps(dict(marked=args.marked_layout, core=row[:4], singleton=row[4],
                              **result, cpu=process_time()-start)), flush=True)
        return
    for i, core in enumerate(CORES, 1):
        if args.case is not None and args.case != i:
            continue
        if process_time() >= start + args.seconds:
            break
        case_start = process_time()
        result = search(core, start + args.seconds, args.trade, not args.no_color, args.stronger)
        print(json.dumps(dict(case=i, core=core, **result, cpu=process_time() - case_start)), flush=True)


if __name__ == "__main__":
    main()
