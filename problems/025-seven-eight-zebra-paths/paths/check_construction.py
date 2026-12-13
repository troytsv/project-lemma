"""Compare direct expansion with one insertion at a time and test all small masks."""
from construct import build
import seven, verify


def main():
    verify.require(build(7, 0) == build(8, 0) == [], "empty board")
    trials = 0
    for h, table in [(7, seven.read()), (8, verify.seeds())]:
        for n, (cut, path) in table.items():
            for q in range(21 if cut else 1):
                w = n + 6*q
                verify.require(build(h, w) == path, (h, n, q))
                if h == 7 and q:
                    masks = range(1 << (6*q)) if q <= 2 else (0, 1, (1 << (6*q))-1)
                    seen = set()
                    for mask in masks:
                        p = build(7, w, mask)
                        seven.path_check(w, p)
                        verify.require([path[0], path[-1]] == [p[0], p[-1]], "endpoints")
                        support = frozenset(p)
                        verify.require(support not in seen, "visited sets coincide")
                        seen.add(support)
                        recovered = sum(1 << i for i in range(6*q) if (5,cut+i) in support)
                        verify.require(mask == recovered, "mask")
                        trials += 1
                if cut:
                    path = verify.insert(path, cut)
    for bad in [(7, 16, 64), (7, 15, 1), (8, 18, 1), (8, -1, 0), (7, 16, -1)]:
        try:
            build(*bad)
        except ValueError:
            continue
        raise ValueError(f"accepted {bad}")
    print(f"Both tables, 240 expansions, {trials} masks and five invalid calls checked.")


if __name__ == "__main__":
    main()
