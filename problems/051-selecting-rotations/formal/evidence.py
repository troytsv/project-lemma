"""Check all nineteen selected modules against the independent referee and dependency walk.

The inventory format and closure checks follow the Mathlib replay for 043.
"""
from collections import Counter, defaultdict, deque
from hashlib import sha256
from io import StringIO
import json
from sys import intern

from buildproof import FORMAL, PROBLEM, ROOT, digest, require

LIBS = set("Init Lean Lake Std Mathlib Aesop Qq Batteries ImportGraph Plausible ProofWidgets LeanSearchClient".split())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GRAPH = ("TYPE", "BODY", "USED", "ROOT")


def reader(text, doc, claims, revision):
    """Read every line of the directory audit and both runs of the type check."""
    lines = iter(text.splitlines())

    def take(expected):
        require(next(lines, None) == expected, f"missing referee record {expected}")

    def reports():
        result = {}
        for i, row in enumerate(claims):
            for q in (row["theorem"], f"LemmaPublicationGateExpected{i}"):
                prefix = f"{row['id']} | {q} | axioms: "
                record = next(lines, "")
                value = record.removeprefix(prefix)
                names = [] if value == "none" else value.split(", ")
                require(record.startswith(prefix) and set(names) <= AXIOMS and
                        names == sorted(set(names)), f"wrong axiom report for {q}")
                put(result, q, names)
        return result

    first = reports()
    take("REFEREE_REVISION " + revision)
    take("ALLOWED_AXIOMS Classical.choice Quot.sound propext")
    modules = sorted(doc["proof"])
    for m in modules:
        path = FORMAL / (m + ".lean")
        take(f"MODULE {m} | {path.relative_to(ROOT).as_posix()} | sha256={doc['proof'][m]}")
    counts = {}
    for m in modules:
        record, prefix = next(lines, ""), f"REFEREE_MODULE {m} "
        value = record.removeprefix(prefix)
        require(record.startswith(prefix) and value.isascii() and value.isdigit() and not value.startswith("0"),
                f"bad module count for {m}")
        counts[m] = int(value)
    take(f"PASS module axiom audit | {len(modules)} modules | {sum(counts.values())} kernel declarations")
    path = PROBLEM / "Statement.lean"
    take(f"STATEMENT {path.relative_to(ROOT).as_posix()} | sha256={digest(path)}")
    require(reports() == first, "axiom reports differ between the contracts and statement sheet")
    take(f"PASS statement contracts | {len(claims)} exact theorem types")
    require(next(lines, None) is None, "unexpected referee output")
    return counts, first


def put(table, key, value):
    require(key not in table, f"repeated field {key}")
    table[key] = value


def add(values, key):
    require(key not in values, f"repeated element {key}")
    values.add(key)


def walk(log, doc, referee_counts):
    """Decode every record emitted by audit/Inventory.lean.in."""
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

    require(counts == referee_counts == Counter(m for g in owners.values() for m in g),
            "module counts or owners differ")
    require(all(table.keys() == owners.keys() for table in [*tags.values(), kind, canon]), "name coverage")
    require(all(canon[n] in g for n, g in owners.items()), "canonical copy not among owners")
    require(not flags, "unsafe or partial declarations")
    require(all(len(g) == 1 for g in owners.values()), "unexpected alias")
    require(final == [len(owners), Counter(kind.values())["theorem"], len(upstream), 0]
            and len(owners) == sum(referee_counts.values()) and len(upstream) > 0, "unexpected inventory totals")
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


def attest(data, claims, first):
    """Follow all local references, then compare the library axioms with the referee."""
    tags, owners = data["tags"], data["owners"]
    results = {}
    for c in claims:
        q = c["theorem"]
        require(data["kind"].get(q) == "theorem", f"no compiled theorem {q}")
        names = reach(tags["USED"], [q])
        libs = {a for n in names for a in tags["ROOT"][n]}
        axioms = {x for a in libs for x in data["upstream"][a][1:]}
        modules = {m for n in names for m in owners[n]}
        require(sorted(axioms) == first[q], f"axiom disagreement at {q}")
        results[q] = dict(declarations=len(names), upstream=len(libs), owners=sorted(modules),
                          axioms=sorted(axioms))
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


def route(body, start, end):
    """Allow compiler-generated intermediates but require references in proof bodies."""
    todo = deque([[start]])
    visited = {start}
    while todo:
        path = todo.popleft()
        for n in sorted(body[path[-1]]):
            if n == end:
                return path + [n]
            if n not in visited:
                visited.add(n)
                todo.append(path + [n])
    raise ValueError(f"missing proof dependency from {start} to {end}")


ROOTS = (
    "TriplePeriod.RotationCount.Stride.full_budget",
    "TriplePeriod.RotationCount.Stride.literal",
    "TriplePeriod.RotationCount.Stride.tower",
    "TriplePeriod.RotationCount.Stride.Parity.triple_iff",
)


def proof_paths(data, claims, owners):
    prefix = "TriplePeriod."
    for c in claims:
        q = c["theorem"]
        require(data["owners"].get(q) == {owners[q]}, f"wrong owner for {q}")
    for n in ("Period", "Covers", "Target", "D", "move", "spike"):
        require(data["owners"].get(prefix + n) == {"TriplePeriod"}, f"missing definition {n}")

    def private(module, short):
        suffix = "." + prefix + short
        names = [n for n, ms in data["owners"].items() if n.endswith(suffix) and ms == {module}]
        require(len(names) == 1 and data["kind"][names[0]] == "theorem",
                f"missing or ambiguous private theorem {short}")
        return names[0]

    witness = {n: private("TripleAttain", "Attain." + n)
               for n in ("construct", "covers_checks", "onto_checks", "chooseShift", "alignPhase",
                         "short_test", "chord_cycle", "sample_step", "sample_cycle")}
    stages = {
        prefix + "three_times_power": [prefix + "target", prefix + "rotated_iff"],
        prefix + "target": [prefix + s for s in ("upper", "attained", "periodPow")],
        prefix + "periodPow": [prefix + "diffPow"],
        prefix + "upper": [prefix + s for s in ("findHead", "same_phase", "no_collision")],
        prefix + "findHead": [prefix + "lastIndex", prefix + "period3", prefix + "hitZero",
                              prefix + "spike_detects", private("TripleHead", "one_phase")],
        prefix + "spike_detects": [prefix + "expandSpikes"],
        prefix + "no_collision": [private("TripleCollision", s) for s in ("descend", "repeat3")],
        prefix + "attained": [witness["construct"], prefix + "periodPow"],
        witness["construct"]: [prefix + "lastIndex", witness["covers_checks"], witness["onto_checks"],
                               witness["short_test"], witness["chord_cycle"]],
        witness["covers_checks"]: [witness[s] for s in ("chooseShift", "sample_step", "sample_cycle")],
        witness["chooseShift"]: [witness["alignPhase"]],
    }
    faults, classes = prefix + "Faults.", prefix + "Classes."
    stride = prefix + "RotationCount.Stride."
    parity = stride + "Parity."
    definitions = {
        "ShiftLoads": [faults + "Safe"],
        "ShiftClasses": [classes + s for s in ("Whole", "Test", "Robust")],
        "ShiftSeed": [stride + s for s in ("Selected", "Essential")],
        "ShiftPair": [stride + s for s in ("chord", "pairMap")],
        "ShiftParity": [parity + s for s in ("sum6", "E", "tripleMap")],
        "ShiftTriple": [parity + s for s in ("pulse", "bitAt")],
        "ShiftSlices": [stride + s for s in ("slot", "row", "space", "complete", "hits", "Profile")],
        "ShiftSurvival": [stride + s for s in ("chart", "accepts", "LossProfile")],
    }
    for module, names in definitions.items():
        for name in names:
            require(data["owners"].get(name) == {module} and data["kind"][name] == "definition",
                    f"wrong definition or owner at {name}")

    def internal(module, ns, short):
        return private("Shift" + module, ns.removeprefix(prefix) + short)

    stages.update({
        stride + "full_budget": [faults + "budget", stride + "simultaneous"],
        faults + "budget": [prefix + "three_times_power", prefix + "periodPow",
                            faults + "total", faults + "attain", faults + "prefix_size"],
        faults + "total": [faults + "per_phase"],
        faults + "per_phase": [faults + "enough", prefix + "findHead", prefix + "same_phase",
                               *[internal("Loads", faults, n)
                                 for n in ("least_head", "restricted", "stable", "slice")]],
        faults + "attain": [prefix + "attained", faults + "uniform"],
        faults + "uniform": [prefix + "rotated_iff", internal("Guarantee", faults, "collapse_onto"),
                             internal("Guarantee", faults, "collapse_move"),
                             internal("Guarantee", faults, "initial_segments")],
        stride + "simultaneous": [stride + "loss_profile"],
        stride + "loss_profile": [stride + "prescribed", stride + "upgrade"],
        stride + "upgrade": [stride + "counted", stride + "entire_row",
                             classes + "resilient", classes + "different", classes + "expense"],
        classes + "expense": [classes + "resilient"],
        stride + "tower": [stride + "prescribed"],
        stride + "literal": [stride + "prescribed"],
        stride + "prescribed": [stride + "one", stride + "two", parity + "three"],
        stride + "one": [stride + "pair_essential", stride + "realize"],
        stride + "two": [stride + "pair_essential", stride + "pair_rank", stride + "realize"],
        stride + "pair_essential": [stride + "read_shift", internal("Pair", stride, "pairCover"),
                                    internal("Pair", stride, "pattern")],
        parity + "three": [parity + "jump", parity + "triple_rank",
                           parity + "triple_essential", stride + "realize"],
        parity + "triple_rank": [internal("Triple", parity, "runPulse")],
        parity + "triple_essential": [parity + "covers", parity + "firstTwo",
                                      internal("Triple", parity, "runPulse"),
                                      internal("Triple", parity, "lastBit")],
        parity + "covers": [parity + "read_three", parity + "repeatE", parity + "columns",
                            internal("Parity", parity, "chooseIndex"), internal("Parity", parity, "agreement")],
        parity + "read_three": [stride + "read_shift"],
        parity + "triple_iff": [parity + "covers", internal("Obstruction", parity, "odd_rows"),
                                internal("Obstruction", parity, "even_cycle")],
        stride + "realize": [stride + s for s in ("same_codim", "test", "cost", "separates", "worst")],
        stride + "worst": [stride + "prescribed_hits", stride + "row_hit"],
        stride + "test": [stride + "prescribed_hits", stride + "row_hit"],
        stride + "separates": [stride + "prescribed_hits"],
        stride + "cost": [stride + "test"],
        stride + "prescribed_hits": [internal("Slices", stride, "independent"),
                                      internal("Slices", stride, "shift_single")],
    })
    body = data["tags"]["BODY"]
    paths = [route(body, source, target) for source, targets in stages.items() for target in targets]
    # The literal version, the tower corollary and the converse for the explicit
    # three-test construction make independent assertions beyond full_budget.
    seen = reach(body, ROOTS)
    require({c["theorem"] for c in claims} <= seen and set(stages) <= seen,
            "claim or witness disconnected from the four conclusions")
    return paths
