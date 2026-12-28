"""Check the actual proof branches in the joined Lean declaration dump.

TYPE edges never serve as evidence of a proof dependency.  This checks the
shape of the replay, independently of the kernel, type and axiom gates.
"""
import re

C = "Capacity16."
I = C + "IntegerExit."
P = C + "Pencil7."
T = P + "Branch."
H = "Heavy16.Certificate."
L = "Heavy.AllLow."
U = "Cov.HighSuffix.All."
J = "Cov.PreJoin.All."


def _require(actual, expected, location):
    missing = set(expected).difference(actual)
    if missing:
        raise AssertionError((location, "missing", len(missing), sorted(missing)[:4]))


def _size(names, count, location):
    if len(names) != count:
        raise AssertionError((location, "count", len(names), "expected", count))


def verify(body, types, owners):
    """body/name and types/name are sets. owners/name names the declaring modules."""
    if body.keys() != types.keys() or body.keys() != owners.keys():
        raise AssertionError("declaration inventories disagree")

    def reach(start):
        seen = set()
        todo = [start]
        while todo:
            name = todo.pop()
            if name not in seen:
                if name not in body:
                    raise AssertionError(("unknown declaration", name))
                seen.add(name)
                todo.extend(body[name])
        return seen

    def edge(src, *targets):
        _require(body.get(src, ()), targets, src)

    def group(prefix, src, targets):
        edge(prefix + src, *(prefix + name for name in targets.split()))

    def family(pattern, count):
        match = re.compile(pattern).fullmatch
        names = {n for n in body if match(n)}
        _size(names, count, pattern)
        return names

    # Both unconditional claims use the same proof, not just the same premise.
    for name, mod in [
        (C + "threshold", "C16Sharp"), (C + "design", "C16Sharp"),
        (C + "local_bound", "C16Sharp"), (H + "weighted_forms", "RFResult"),
        (I + "of_forms", "IXFinal"), (C + "Pencil8.geometry", "EPGeometry"),
        (P + "triangle_ready", "TriReady"),
    ]:
        actual = owners.get(name)
        if actual != mod and set(actual or ()) != {mod}:
            raise AssertionError((name, "owner", actual, mod))
    for name in ("threshold", "design", "maximum_from_local", "distinct_from_local", "local_bound"):
        conditional = name not in ("threshold", "design")
        if (C + "LocalBound" in types[C + name]) != conditional:
            raise AssertionError((name, "LocalBound in type", conditional))
    group(C, "threshold", "maximum_from_local local_bound")
    group(C, "design", "distinct_from_local local_bound")
    group(C, "distinct_from_local", "full_iff maximum_from_local")
    edge(C + "local_bound", H + "weighted_forms", I + "of_forms")
    threshold, design = (reach(C + name) for name in ("threshold", "design"))
    _require(design, threshold - {C + "threshold"}, "distinct model")

    # Original ID grouping, both seven-four entrances and the six residual
    # capacities. In particular the special 44-point witness cannot be
    # replaced by the ordinary seed at 13 used in the period step.
    group(C, "maximum_from_local", "maximum_of price_from_local absent_from_local")
    edge(C + "maximum_from_local", "Eight.no_cover")
    group(C, "price_from_local", "weighted Weighted.geometry Weighted.min_four")
    group(C, "absent_from_local", "weighted Weighted.literal Weighted.min_four")
    group(C, "weighted", "Points.group")
    for name in ("literal", "geometry"):
        group(C + "Weighted.", name, "seven " + name + "_test")
    group(C, "maximum_of", "cut no_ten duplicate_cover restrict_cover attain")
    group(C, "cut", "edge_cases fail_price")
    group(C, "attain", "lower restrict_cover")
    group(C, "lower", "special_fit special_clash ordinary_witness shared_clash certified")
    group(C, "ordinary_witness", "ordinary_step packet_fit fit_append base_good")
    _require(reach(C + "lower"), {C + "seed" + str(i) for i in range(3, 30)} |
             {C + "special", C + "specialTypes", C + "last_fit"}, "lower witnesses")
    edge("Eight.no_cover", "Eight.Table.root", "Eight.from_root")
    _require(reach("Eight.no_cover"), "Eight.board_start Eight.underprice Eight.point_fit "
             "Eight.fits_target Eight.move Eight.advance Eight.fills_hit Eight.via Eight.fetch "
             "Column.flag".split(), "27/8 physical proof")
    steps = family(r"Eight\.Table\.links\d+\._proof_\d+", 2612)
    _require(reach("Eight.Table.root"), steps, "27/8 table")
    for n in steps:
        edge(n, "Eight.pass")

    # Classify the *same* weighting. Separate the conditional branch from
    # the low data so that an unrelated use of a page cannot satisfy the test.
    edge(H + "weighted_forms", H + "weighted_of_suffixes", L + "suffixes")
    edge(H + "weighted_of_suffixes", C + "Weighted.unit_data", H + "unit_of_suffixes")
    group(C + "Weighted.", "unit_data", "cap total pos")
    edge(H + "unit_of_suffixes", H + "reaches_book", H + "via_index", "Heavy16.Price.closed")
    group(H, "reaches_book", "at_book")
    edge(H + "at_book", "Prefix16.indexed", J + "application")
    edge("Prefix16.indexed", "Prefix16.six_layers", "Road.Tree.readback")
    edge(H + "via_index", H + "classify", H + "forms", "Heavy16.Price.choose")
    _require(reach(H + "via_index"), "Heavy16.select_six Sparse16.matrix Heavy16.Price.ten "
             "Heavy16.Price.low Heavy.Global.physical Heavy.sound".split(), "physical classification")
    edge("Heavy16.Price.closed", "Heavy16.Price.head_row", "Heavy16.Price.pay_given", U + "derive")
    edge("Heavy16.Price.pay_given", "Heavy16.Price.follow", "HighLiteral16.terminal")
    edge("HighLiteral16.terminal", "HighLiteral16.on_original", "HighLiteral16.pull")

    prefixes = {f"{k}x{i}" for k, width in enumerate((1, 1, 3, 11, 36, 182), 1)
                for i in range(width)}
    edge(J + "application", J + "layers")
    _require(reach(J + "layers"), {J + "s" + a for a in prefixes}, "six layers")
    for a in prefixes:
        edge(J + "s" + a, "Cov.PreJoin.select", *(J + t + a for t in "acv"))
    high = family(r"Cov\.HighSuffix\.All\.pass\d+p\d+", 128)
    _require(reach(U + "derive"), high, "high prices")
    for n in high:
        edge(n.replace(".pass", ".d"), n)
    edge(L + "suffixes", L + "rows")
    group(L, "rows", "partL partR")
    rows = {f"{L}R_{i}.certified" for i in range(1, 1226)}
    pages = family(r"Heavy\.AllLow\.R_\d+\.check\d+", 1505)
    _require(reach(L + "rows"), rows | pages, "low prices")
    for page in pages:
        edge(page.rsplit(".", 1)[0] + ".certified", page)

    # Case 1 pays on inclusion. The three exact presentations need the
    # transported weights, triangle normalization, grid ties and tetrahedron.
    edge(I + "of_forms", I + "answer", I + "price_eight", P + "triangle_ready")
    group(I, "answer", "transport presentations first second third fourth")
    edge(I + "answer", C + "Weighted.min_four")
    edge(I + "transport", *(P + x for x in ("reweight", "pull_apply", "load_send", "permute_fours")))
    edge(I + "price_eight", C + "EPCase.eight", C + "Pencil8.geometry")
    group(C, "EPCase.eight", "Pencil8.primary Pencil8.contact Pencil8.secondary Pencil8.totals")
    edge(C + "Pencil8.geometry", *(C + "Pencil8.Incidence." + x for x in
                                 ("lower", "triple", "full", "miss", "five")))
    group(P, "triangle_ready", "triangle_normalize")
    group(P, "triangle_normalize", "normalize triangle_motion")
    group(P, "triangle_motion", "Tri.complete")
    edge(I + "third", C + "Grid.grid")
    group(C + "Grid.", "grid", "bound equality")
    edge(I + "fourth", *(C + "Tetra." + x for x in ("upper", "no65", "no82", "no137")))
    edge(I + "second", P + "Pay.common", T + "small")
    group(P + "Pay.", "common", "choose consequence")
    group(P + "Pay.", "choose", "first_ok split second_ok")
    group(T, "small", "covered reject")
    edge(T + "reject", P + "Pay.at_small")
    trees = {f"{T}cert{r:02d}_{i}_ok" for r in range(16) for i in range(1 if r else 8)}
    _require(body[T + "covered"], trees, "integer trees")
    chunks = family(r".*\.Capacity16\.Pencil7\.Branch\.cert\d\d_\d_(?:[01]+|r)_ok", 93)
    for root in trees:
        stem = "." + root[:-2]
        pieces = {n for n in chunks if stem in n}
        if not pieces:
            raise AssertionError((root, "no price pieces"))
        _require(reach(root), pieces, root)
    _require(reach(T + "covered"), chunks, "all integer pieces")
    return dict(threshold=len(threshold), design=len(design), eight=len(steps),
                prefixes=len(prefixes), high=len(high), low=len(rows), pages=len(pages),
                trees=len(trees), pieces=len(chunks))


def negatives(body, types, owners):
    """Sever one join and one deep certificate without changing the inventory."""
    verify(body, types, owners)
    rejected = []
    for src, dst in ((I + "of_forms", P + "triangle_ready"),
                     (L + "R_1.certified", L + "R_1.check16")):
        cut = dict(body)
        cut[src] = set(body[src]) - {dst}
        try:
            verify(cut, types, owners)
        except AssertionError as error:
            if src not in str(error) and dst not in str(error):
                raise
            rejected.append([src, dst])
        else:
            raise AssertionError(("accepted deletion", src, dst))
    return rejected
