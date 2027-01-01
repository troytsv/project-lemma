"""Check the seventeen compiled modules against the independent referee and dependency walk.

The inventory format and closure checks follow the Mathlib replays for 043 and 048.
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


def proof_paths(data, claims, required):
    """Match every entry to its owner and follow the proof bodies across the two criteria."""
    prefix = "SimpleLeave."
    owners, kinds = data["owners"], data["kind"]
    body = data["tags"]["BODY"]
    edges = []
    for c, (key, source, module) in zip(claims, required, strict=True):
        q = c["theorem"]
        require(key == c["id"] and kinds.get(source) == "theorem" and
                owners.get(source) == {module}, f"wrong original declaration for {key}")
        if q != source:
            require(owners.get(q) == {"Paper049"} and source in body[q],
                    f"detached small-type statement for {key}")
            edges.append([q, source])

    definitions = {
        "Anchored": ("Family", "faces", "star", "load", "Solves"),
        "Gluing": ("Pencil", "candidates"),
        "AllWidths": ("Checks",),
        "PairLink": ("PairGlobal.Tests",),
        "PairEnd": ("pairBlock",),
        "PairPath": ("follows",),
        "SteinerBridge": ("Retains", "uncovered"),
        "SteinerThreshold": ("PairRepairs",),
        "ThresholdCases": ("EightLabels.Input", "EightLabels.common", "EightLabels.good",
                           "EightLabels.bad", "EightLabels.full", "EightLabels.near"),
        "PairEndCases": ("PairEndCases.triangles", "PairEndCases.sixCycle"),
        "SteinerPlane": ("ThirteenLabels.line", "ThirteenLabels.plane", "ThirteenLabels.dozen"),
    }
    for module, names in definitions.items():
        for short in names:
            name = prefix + short
            kind = "other" if short in ("Solves", "Pencil") else "definition"
            require(owners.get(name) == {module} and kinds[name] == kind, f"wrong model for {name}")

    private = {}
    for module, names in {
        "AllWidths": ("short_lists",),
        "PairSingle": ("point_budget", "missing_once", "find_block", "lifted_shadow",
                       "facet_bound", "finish_lift"),
        "PairEnd": ("split_supported_pair",),
        "SteinerThreshold": ("Threshold.extract", "Threshold.restore", "Threshold.fresh_unique"),
        "PairAnswers": ("EightLabels.link_at_zero",),
    }.items():
        for short in names:
            suffix = "." + prefix + short
            selected = [n for n, ms in owners.items() if n.endswith(suffix) and ms == {module}]
            require(len(selected) == 1 and kinds[selected[0]] == "theorem",
                    f"missing or ambiguous private theorem {short}")
            put(private, short, selected[0])

    stages = {
        "steiner_extension": ("extend_through", "Retains.fresh_size"),
        "extend_through": ("all_widths", "uncovered_divisor", "uncovered_size", "separate_blocks"),
        "uncovered_size": ("residual_identity",),
        "uncovered_divisor": ("residual_identity",),
        "residual_identity": ("old_incidence",),
        "Retains.fresh_size": ("Retains.volume", "Retains.link_count"),
        "all_widths": ("anchored", "unique"),
        "anchored": ("short_lists",),
        "no_critical": ("short_lists", "unique"),
        "short_lists": ("assemble", "Checks.child"),
        "assemble": ("Pencil.agree", "assemble_lists"),
        "Pencil.agree": ("force_block",),
        "assemble_lists": ("solve_candidates", "enough_candidates"),
        "solve_candidates": ("saturated", "exact_rows"),
        "unique": ("Solves.recover",),
        "Solves.recover": ("Solves.forced",),
        "Solves.forced": ("force_block",),
        "steiner_threshold": ("Threshold.decision", "Threshold.determined", "Retains.fresh_size"),
        "Threshold.determined": ("Threshold.extract", "Threshold.fresh_unique"),
        "Threshold.decision": ("boundary_iff", "Threshold.trigger", "Threshold.edge",
                               "Threshold.extract", "Threshold.restore"),
        "Threshold.trigger": ("residual_identity",),
        "Threshold.extract": ("Retains.balance", "Retains.fresh_size"),
        "Threshold.restore": ("separate_blocks",),
        "boundary_iff": ("boundary_anchored_iff", "PairGlobal.link_iff"),
        "boundary_anchored_iff": ("PairGlobal.necessary", "PairGlobal.sufficient"),
        "PairGlobal.necessary": ("PairGlobal.restrict_split",),
        "PairGlobal.sufficient": ("single_descent", "no_critical", "PairGlobal.Tests.child"),
        "Threshold.steiner_path": ("path_iff", "Threshold.extract", "Threshold.restore",
                                   "uncovered_size", "uncovered_divisor"),
        "path_iff": ("pair_point", "pair_end", "single_descent", "no_critical"),
        "single_descent": ("PairGlobal.restrict_split", "single_lift"),
        "single_lift": ("lifted_shadow", "facet_bound", "point_budget", "missing_once",
                        "find_block", "finish_lift"),
        "finish_lift": ("subtract_shadow",),
        "pair_point": ("no_critical", "PairGlobal.restrict_split"),
        "pair_end": ("pairBlock_forced", "pairBlock_face", "split_supported_pair"),
        "pairBlock_face": ("pairBlock_card",),
        "split_supported_pair": ("subtract_shadow", "anchored"),
        "EightLabels.two_graphs": ("EightLabels.link_at_zero", "EightLabels.three_pass",
                                   "EightLabels.three_fail"),
        "EightLabels.link_at_zero": ("residual_identity",),
        "EightLabels.two_answers": ("Threshold.steiner_path", "EightLabels.three_pass",
                                    "EightLabels.three_fail"),
        "EightLabels.three_pass": ("steiner_threshold",),
        "EightLabels.three_fail": ("steiner_threshold", "EightLabels.trapped"),
        "EightLabels.two_missing": ("steiner_extension",),
        "PairEndCases.meeting": ("pair_end",),
        "PairEndCases.cycle_failure": ("pair_end",),
        "ThirteenLabels.recover_four_set": ("identify_fill",),
        "SevenLabels.one_short": ("identify_fill",),
        "SevenLabels.two_short": ("blocked_row",),
        "identify_fill": ("steiner_extension",),
        "SevenLabels.floor_failure": ("Retains.volume",),
        "FourLabels.point_failure": ("Retains.link_count",),
        "ThresholdFloor.floor_trap": ("Retains.volume",),
    }

    def original(short):
        return private.get(short, prefix + short)

    for name, targets in stages.items():
        for target in targets:
            edges.append(route(body, original(name), original(target)))
    roots = {prefix + n for n in ("steiner_extension", "steiner_threshold", "Threshold.steiner_path")}
    seen = reach(body, roots)
    require(all(q in seen for _, q, _ in required if not q.startswith((
        prefix + "EightLabels.", prefix + "SevenLabels.", prefix + "ThirteenLabels.",
        prefix + "FourLabels.", prefix + "PairEndCases.", prefix + "ThresholdFloor."))),
        "a general result is disconnected from the three packing theorems")
    require(set(private.values()) <= reach(body, [c["theorem"] for c in claims]),
            "private argument disconnected from the contracts")
    return edges
