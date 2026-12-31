"""Check the imported declarations, dependency edges and the two statement passes."""
from collections import Counter, defaultdict
from hashlib import sha256
from io import StringIO
import json
from sys import intern

from buildproof import FORMAL, PROBLEM, ROOT, digest, require

LIBS = set("Init Lean Lake Std Mathlib Aesop Qq Batteries ImportGraph Plausible ProofWidgets LeanSearchClient".split())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GRAPH = ("TYPE", "BODY", "USED", "ROOT")


def declaration_total(doc):
    rows = doc["declarations"]
    require(set(rows) == set(doc["order"]) and len(rows) == 14
            and all(type(v) is int and v > 0 for v in rows.values()),
            "missing declaration counts from a checked build")
    return sum(rows.values())


def check_reader(log, doc, claims):
    """Require the complete direct check, module pass and check against Statement.lean."""
    lines = iter(log.splitlines())
    reports = (FORMAL / "expected-axioms.txt").read_text(encoding="utf-8").splitlines()
    require(len(reports) == 2 * len(claims) == 38, "missing expected axiom reports")

    def take(expected):
        require(next(lines, None) == expected, f"missing or wrong referee line {expected[:120]}")

    def check_reports():
        for i, row in enumerate(claims):
            for j, target in enumerate((row["theorem"], f"LemmaPublicationGateExpected{i}")):
                line = reports[2 * i + j]
                heading = f"{row['id']} | {target} | axioms: "
                used = line.removeprefix(heading)
                names = [] if used == "none" else used.split(", ")
                require(line.startswith(heading) and names == sorted(set(names)) and set(names) <= AXIOMS,
                        f"bad axiom list {target}")
                take(line)

    check_reports()
    require(next(lines, "").startswith("REFEREE_REVISION "), "missing referee revision")
    take("ALLOWED_AXIOMS Classical.choice Quot.sound propext")
    for n in sorted(doc["proof"]):
        path = FORMAL / (n + ".lean")
        take(f"MODULE {n} | {path.relative_to(ROOT).as_posix()} | sha256={doc['proof'][n]}")
    for n in sorted(doc["declarations"]):
        take(f"REFEREE_MODULE {n} {doc['declarations'][n]}")
    counts = declaration_total(doc)
    take(f"PASS module axiom audit | 14 modules | {counts} kernel declarations")
    sheet = PROBLEM / "Statement.lean"
    take(f"STATEMENT {sheet.relative_to(ROOT).as_posix()} | sha256={digest(sheet)}")
    check_reports()
    take("PASS statement contracts | 19 exact theorem types")
    require(next(lines, None) is None, "trailing referee material")


def put(table, key, value):
    require(key not in table, f"repeated field {key}")
    table[key] = value


def add(values, key):
    require(key not in values, f"repeated element {key}")
    values.add(key)


def walk(log, doc):
    """Decode every record emitted by checks/joint/Inventory.lean.in."""
    modules, observed, flags = set(doc["proof"]), set(), set()
    counts, canon, kind, upstream = {}, {}, {}, {}
    tags = {k: {} for k in GRAPH}
    owners = defaultdict(set)
    final = None
    with StringIO(log) as stream:
        for line in stream:
            require(final is None, "records after final count")
            role, token, *args = (intern(v) for v in line.rstrip("\r\n").split("\t"))
            if role == "SEEN":
                require(not args and (token in modules or token.split(".")[0] in LIBS), token)
                add(observed, token)
            elif role == "MODULE":
                count, *refs = args
                require(token in modules and token in observed and set(refs) <= observed, token)
                # The non-module compiler records two implicit Init imports.
                require(refs == ["Init", "Init", *doc["imports"][token]], f"imports of {token}")
                put(counts, token, int(count))
            elif role == "OWNER":
                n, selected = args
                require(token in counts and selected in modules, token)
                require(canon.setdefault(n, selected) == selected, f"inconsistent canonical copy of {n}")
                add(owners[n], token)
            elif role == "UP":
                origin, *used = args
                require(origin in observed and origin.split(".")[0] in LIBS and origin not in modules, token)
                require(token not in owners and set(used) <= AXIOMS and len(set(used)) == len(used), token)
                put(upstream, token, (origin, *used))
            elif role == "FLAG":
                require(not args, token)
                add(flags, token)
            elif role in GRAPH:
                if role == "ROOT":
                    typ, *args = args
                    require(typ in ("definition", "theorem", "other"), f"bad kind for {token}")
                    put(kind, token, typ)
                require(len(set(args)) == len(args), f"duplicate reference from {token}")
                put(tags[role], token, set(args))
            elif role == "FINAL":
                final = list(map(int, [token, *args]))
            else:
                raise ValueError(f"unknown record {role}")

    require(counts == doc["declarations"] == Counter(m for g in owners.values() for m in g),
            "module counts or owners differ")
    require(all(table.keys() == owners.keys() for table in [*tags.values(), kind, canon]), "name coverage")
    require(all(canon[n] in g for n, g in owners.items()), "canonical copy not among owners")
    require(not flags, "unsafe or partial declarations")
    require(all(len(g) == 1 for g in owners.values()), "unexpected alias")
    require(final == [len(owners), Counter(kind.values())["theorem"], len(upstream), 0]
            and len(owners) == declaration_total(doc) and len(upstream) > 0, "unexpected inventory totals")
    external = set()
    for n, refs in tags["USED"].items():
        both = tags["TYPE"][n] | tags["BODY"][n]
        require(both <= refs and all(m in owners for m in refs), f"unresolved project reference at {n}")
        require(both == refs or kind[n] == "other", f"unaccounted term reference at {n}")
        external.update(tags["ROOT"][n])
    require(external == upstream.keys() and set(kind).isdisjoint(upstream), "unaccounted library input")
    return dict(counts=counts, observed=observed, owners=dict(owners), canon=canon, tags=tags,
                kind=kind, flags=flags, upstream=upstream, final=final)


def reach(graph, start):
    seen, pending = set(), list(start)
    while pending:
        n = pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(graph[n])
    return seen


def attest(data, claims):
    """Compute transitive library dependencies independently of the per-theorem reports."""
    tags, owners = data["tags"], data["owners"]
    proofs = {n for n, kind in data["kind"].items() if kind == "theorem"}
    danger = reach(tags["USED"], proofs) & data["flags"]
    require(not danger, f"compiler implementation in theorem dependencies {sorted(danger)[:5]}")
    results = {}
    reports = (FORMAL / "expected-axioms.txt").read_text(encoding="utf-8").splitlines()
    for i, c in enumerate(claims):
        q = c["theorem"]
        require(q in proofs, f"no theorem {q}")
        names = reach(tags["USED"], [q])
        up = {a for n in names for a in tags["ROOT"][n]}
        axioms = {x for a in up for x in data["upstream"][a][1:]}
        modules = {m for n in names for m in owners[n]}
        expected = ", ".join(sorted(axioms)) or "none"
        require(reports[2 * i].endswith(" | axioms: " + expected), f"axioms from dependency walk {q}")
        results[q] = dict(declarations=len(names), upstream=len(up), owners=len(modules), axioms=sorted(axioms))
    return results


def sha_map(table):
    h = sha256()
    for n, values in sorted(table.items()):
        h.update(json.dumps([n, sorted(values)], ensure_ascii=False, separators=(",", ":")).encode() + b"\n")
    return h.hexdigest()


def fingerprint(data):
    hashes = {t: sha_map(edges) for t, edges in data["tags"].items()}
    hashes["origins"] = sha_map(data["owners"])
    hashes["chosen"] = sha_map({n: [a] for n, a in data["canon"].items()})
    hashes["kinds"] = sha_map({n: [a] for n, a in data["kind"].items()})
    hashes["upstream"] = sha_map(data["upstream"])
    return hashes


# Proof-term edges, excluding references only in the statements.
P = "PrimePowerSum."
T = "TwoTests."
ONE = "_private.TTOne.0." + T
OPP = "_private.TTOpposite.0." + T
POS = "_private.TTPositions.0." + T
MAP = "_private.TTMaps.0." + T
INT = "_private.TTInteger.0." + T
PRI = "_private.TTPrinted.0." + T
FIRST = {"PPSpec", "PPInteger", "PPLower", "PPBound", "PPAnchor", "PPCoset"}
STEPS = {
    P + "prime_power_least": [P + "prime_power_iff"],
    P + "prime_power_iff": [P + "above", P + "below"],
    P + "below": ["_private.PPLower.0." + P + "hit", "_private.PPLower.0." + P + "copies"],
    P + "above": [P + "prime_power_coset", P + "of_opposite",
                  "_private.PPInteger.0." + P + "lift_nonzero", "_private.PPInteger.0." + P + "zero_iff"],
    P + "of_opposite": ["_private.PPCoset.0." + P + "lift_cancel"],
    P + "prime_power_coset": [P + "length_of_nonzero", P + "opposite_of_bound"],
    P + "length_of_nonzero": ["_private.PPBound.0." + P + k for k in ("switch_all", "period_power")],
    P + "opposite_of_bound": [P + "anchor", P + "tally_insert", P + "realized"],
    P + "anchor": [P + "shift_identity", P + "realized"],
    T + "mixed_least": [T + "mixed_squares"],
    T + "mixed_squares": [T + "second_moduli"],
    T + "second_moduli": [T + "two_maps", INT + "integral_test", INT + "reduce_onto",
                          T + "second_moduli._simp_1", T + "second_moduli._simp_2"],
    T + "second_moduli._simp_1": [INT + "reduce_ne"],
    T + "second_moduli._simp_2": [INT + "reduce_zero"],
    INT + "reduce_ne": [INT + "reduce_zero"],
    T + "two_maps": [T + "positions", MAP + "unit_fit", MAP + "multiple_of_prime"],
    T + "avoiding_iff": [T + "positions"],
    T + "positions": [T + "one_side", T + "split_avoiding", POS + "signed_obstruction"],
    POS + "signed_obstruction": [POS + k for k in ("axes_total", "axis_read", "smaller", "charged")],
    T + "one_side": [ONE + k for k in ("switch_all", "axis_zero", "scaled_product", "expand", "frob")],
    ONE + "switch_all": [ONE + "switch_one"],
    ONE + "switch_one": [ONE + "stable_add"],
    T + "selected_cost": [T + "one_side"],
    T + "split_avoiding": [OPP + k for k in
                            ("split_of_no_coset", "of_local_periods", "first_period", "all_killed")],
    OPP + "of_local_periods": [OPP + "lift_cancel"],
    OPP + "split_of_no_coset": [P + "anchor", P + "realized", P + "tally_insert"],
    T + "identity_cancellation": [P + "shift_identity", P + "realized"],
    T + "split_at_maximum": [T + "identity_cancellation", PRI + "periods_of_vanishing"],
    PRI + "periods_of_vanishing": [P + "realized", P + "tally_insert"],
}


def graph_checks(data, claims):
    bindings = json.loads((FORMAL / "bindings.json").read_bytes())
    steps = dict(STEPS)
    for b, c in zip(bindings, claims, strict=True):
        src, dst = c["theorem"], b["original"]
        require(data["owners"].get(dst) == {b["module"]} and data["kind"][dst] == "theorem",
                f"unexpected binding {dst}")
        if src != dst:
            wrapper = "Paper043" if dst.startswith(P) else "Paper043V2"
            require(data["owners"][src] == {wrapper}, f"wrong specialization {src}")
            steps[src] = [dst]

    def verify(body):
        for root, targets in steps.items():
            require(data["kind"][root] == "theorem" and set(targets) <= body[root],
                    f"missing proof edge from {root}")

    body = data["tags"]["BODY"]
    verify(body)
    seen = reach(data["tags"]["USED"], [P + "prime_power_least"])
    outside = {n for n, g in data["owners"].items() if g <= FIRST and n not in seen}
    require(all(data["owners"][n] <= FIRST for n in seen), "original proof gained an outside dependency")
    require(len(seen) == 44 and outside == {P + k + ".eq_1" for k in ("tally", "factors")} |
            {"_private.PPInteger.0." + P + "residues.eq_1"}, "unexpected least-length closure")
    # Every new named proof must contribute to at least one checked original.
    closed = reach(data["tags"]["USED"], [c["theorem"] for c in claims])
    require(set(steps) <= closed and all(v in closed for vs in steps.values() for v in vs),
            "unreachable proof route")
    for root, target in ((n, m) for n, refs in steps.items() for m in refs):
        broken = dict(body)
        broken[root] = broken[root] - {target}
        try:
            verify(broken)
        except ValueError:
            continue
        raise ValueError(f"accepted missing proof edge {root} to {target}")
    return steps
