"""Replay an orbit-splitting certificate for a doubled core using direct row counts."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from time import process_time


def require(test, message):
    if not test:
        raise ValueError(message)


def verify(data):
    core = data["core"]
    target = data["goal"]
    require(core == [15, 113, 897, 1170, 7169] and target == 10, "wrong root")
    masks = data["patterns"]
    actions = data["permutations"]
    nodes = data["nodes"]

    def excess(a, b):
        return (a & b).bit_count() - 1

    expected = {s for s in range(2**15) if s.bit_count() == 4 and s not in core
                and all(s & a for a in core) and 2 * sum(excess(s, a) for a in core) <= 5}
    require(set(masks) == expected and len(masks) == len(expected), "incomplete pool")
    index = {m: j for j, m in enumerate(masks)}

    def image(m, p):
        return sum(1 << p[k] for k in range(15) if m & (1 << k))

    moved = []
    for p in actions:
        require(sorted(p) == list(range(15)), "nonpermutation")
        require({image(m, p) for m in core} == set(core), "changed core")
        moved.append(tuple(index[image(m, p)] for m in masks))

    @cache
    def fits(selected):
        physical = core * 2 + [masks[i] for i in selected]
        return (all(a & b for a, b in combinations(physical, 2))
                and all(sum(excess(a, b) for b in physical) <= 8 for a in set(physical))
                and all(sum(m >> j & 1 for m in physical) <= 12 for j in range(15)))

    reached = set()
    counts = Counter()
    def visit(node, chosen, live):
        require(0 <= node < len(nodes) and node not in reached, "cycle or repeated node")
        reached.add(node)
        item = nodes[node]
        require(chosen == frozenset(item["chosen"]), "wrong prefix")
        kept = frozenset(item["kept"])
        require(kept <= live and chosen.isdisjoint(kept), "invalid retained pool")
        require(all(not fits(chosen | {a}) for a in live - kept), "unjustified omission")
        counts[item["kind"]] += 1
        if item["kind"] == "count":
            require(len(kept) + len(chosen) < target, "invalid cardinal bound")
        elif item["kind"] == "color":
            bins = item["bins"]
            require(kept <= {a for group in bins for a in group}, "uncovered color")
            require(len(bins) + len(chosen) < target, "invalid color bound")
            for group in bins:
                for a, b in combinations(group, 2):
                    require(a != b and not fits(chosen | {a, b}), "compatible color pair")
        elif item["kind"] == "split":
            pick = item["pick"]
            orbit = set()
            require(pick in kept, "invalid representative")
            for a, g in item["witnesses"]:
                p = moved[g]
                require(a in kept and p[a] == pick, "invalid transport")
                require({p[x] for x in chosen} == chosen and {p[x] for x in kept} == kept,
                        "transport changed the search state")
                orbit.add(a)
            require(pick in orbit, "missing representative")
            visit(item["no"], chosen, kept - orbit)
            visit(item["yes"], chosen | {pick}, kept - {pick})
        else:
            raise ValueError("unknown proof rule")

    visit(len(nodes)-1, frozenset(), frozenset(range(len(masks))))
    require(len(reached) == len(nodes), "unreachable nodes")
    return counts, fits.cache_info().currsize


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    start = process_time()
    stats, tests = verify(json.loads(args.certificate.read_bytes()))
    print(f"Verified {sum(stats.values())} nodes {dict(stats)} with {tests} distinct packing tests in {process_time()-start:.3f} CPU seconds.")
