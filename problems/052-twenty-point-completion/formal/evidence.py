"""Check the fourteen proof modules against the referee and the dependency walk.

The inventory format and closure checks follow the Mathlib replays for 043 and 051.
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
    "ReadSharp.both", "ReadShort.actual_row", "ReadTwenty.bound", "ReadTwenty.meetings",
    "ReadTwenty.parity", "ReadTwenty.counterexample", "ReadAgreement.limit",
    "ReadAgreement.example_pair",
)

# Each value is a list of required destinations, not a claim that the
# elaborated term mentions them directly. A colon marks a private name.
STAGES = {
    "ReadSharp.both": ["ReadSharp.result", "ReadSharp.next_size", "ReadShort.result", "ReadTwenty.result"],
    "ReadSharp.result": ["Twenty.blocked_size", "Twenty.blocked_packing", "Twenty.blocked_last"],
    "ReadSharp.next_size": ["ReadShort.unique_row"],
    "ReadShort.unique_row": ["Twenty.just_one"],
    "ReadShort.actual_row": ["Twenty.fortieth"],
    "ReadShort.result": ["Twenty.unique_forty"],
    "ReadTwenty.result": ["ReadTwenty.no_renaming"],
    "ReadTwenty.bound": ["Twenty.upper"],
    "ReadTwenty.meetings": ["Twenty.even_meet"],
    "ReadTwenty.counterexample": ["ReadTwenty.mixed", "ReadTwenty.plain", "ReadTwenty.no_renaming"],
    "ReadTwenty.mixed": ["Twenty.mixed_opt"],
    "ReadTwenty.plain": ["Twenty.plain_opt"],
    "ReadTwenty.no_renaming": ["Twenty.separate", "Twenty.mixed_sum", "Twenty.plain_test"],
    "ReadTwenty.parity": ["Twenty.plain_test", "Twenty.mixed_sum"],
    "Twenty.upper": ["Twenty.total_degree", "Twenty.link"],
    "Twenty.even_meet": ["Twenty.total_degree", "Twenty.link"],
    "Twenty.link": ["Twenty.pair_bound", "Twenty.link_mass", "Twenty.ordered", "Twenty.endpoints"],
    "Twenty.fortieth": ["Twenty.near_of_packing", "Twenty.missing_fits", "Twenty.addition_iff", "Twenty.completion_iff"],
    "Twenty.just_one": ["Twenty.near_of_packing", "Twenty.missing_fits", "Twenty.unique_addition_iff"],
    "Twenty.unique_forty": ["Twenty.near_of_packing", "Twenty.missing_fits", "Twenty.unique_extension_iff"],
    "Twenty.unique_extension_iff": ["Twenty.completion_iff"],
    "Twenty.completion_iff": ["Twenty.addition_iff"],
    "Twenty.unique_addition_iff": ["Twenty.addition_iff"],
    "Twenty.addition_iff": ["Twenty.only_addition", "TwentyDeficit:insert_compatible"],
    "Twenty.near_of_packing": ["Twenty.degree_cases", "Twenty.deficient_card", "Twenty.full_filter_card"],
    "Twenty.degree_cases": ["Twenty.degree_range"],
    "Twenty.deficient_card": ["Twenty.degree_range"],
    "Twenty.degree_range": ["Twenty.deletion_bound", "Twenty.link"],
    "Twenty.deletion_bound": ["Twenty.short_link"],
    "Twenty.short_link": ["Twenty.link", "Twenty.pair_bound", "TwentyDeficit:short_price", "TwentyDeficit:short_endpoints"],
    "Twenty.missing_fits": ["TwentyFit:count_twice", "TwentyFit:low_partners", "TwentyFit:split_count"],
    "TwentyFit:count_twice": ["Twenty.star_full", "Twenty.common_group", "Twenty.avoid_quartet"],
    "TwentyFit:low_partners": ["Twenty.low_highs"],
    "Twenty.star_full": ["Twenty.full_lower"],
    "Twenty.low_highs": ["Twenty.full_lower"],
    "Twenty.common_group": ["TwentyCore:only_partner"],
    "Twenty.avoid_quartet": ["Twenty.incidences"],
    "Twenty.separate": ["TwentyOdd:sumParity", "TwentyOdd:countIncidences"],
    "Twenty.blocked_last": ["TwentyData:plain_star_size", "TwentyData:blocked_keeps_star", "Twenty.link"],
    "TwentyData:plain_star_size": ["Twenty.plain_opt", "Twenty.total_degree", "Twenty.link"],
    "Twenty.blocked_size": ["TwentyData:blocked_valid"],
    "Twenty.blocked_packing": ["TwentyData:blocked_valid"],
    "TwentyData:blocked_valid": ["TwentyData:prepend", "TwentyData:common_valid"],
    "Twenty.plain_opt": ["TwentyData:prepend", "TwentyData:common_valid"],
    "Twenty.mixed_opt": ["TwentyData:prepend", "TwentyData:common_valid"],
    "Twenty.plain_test": ["TwentyData:mask_inter"],
    "Twenty.mixed_sum": ["TwentyData:checked_rows"],
    "TwentyData:common_valid": ["TwentyData:checked_rows"],
    "TwentyData:checked_rows": ["TwentyData:prepend"],
    "TwentyData:prepend": ["TwentyData:add_row"],
    "TwentyData:add_row": ["TwentyData:meet_bound"],
    "TwentyData:meet_bound": ["TwentyData:mask_inter", "TwentyData:strip_bound"],
    "TwentyData:strip_bound": ["TwentyData:unique_drop"],
    "ReadAgreement.limit": ["Twenty.common_bound"],
    "ReadAgreement.example_pair": ["Twenty.agreement"],
    "Twenty.agreement": ["Twenty.common_bound", "Twenty.common_lower", "Twenty.mixed_opt",
                         "Twenty.plain_opt", "Twenty.separate", "Twenty.mixed_sum", "Twenty.plain_test"],
    "Twenty.common_lower": ["TwentyData:common_valid"],
    "Twenty.common_bound": ["SharpClient:isolated", "SharpClient:distinguishing_row",
                            "SharpClient:one_loss", "Twenty.opt_degree", "Twenty.even_meet"],
    "SharpClient:isolated": ["Twenty.incidences"],
    "SharpClient:distinguishing_row": ["Twenty.opt_degree", "Twenty.pair_bound"],
    "SharpClient:one_loss": ["Twenty.full_lower", "Twenty.star_full",
                             "Twenty.opt_degree", "Twenty.pair_bound"],
    "Twenty.opt_degree": ["Twenty.total_degree", "Twenty.link"],
}


def private_name(data, module, short, kind="theorem"):
    suffix = ".Twenty." + short
    names = [n for n, ms in data["owners"].items() if ms == {module} and n.endswith(suffix)]
    require(len(names) == 1 and data["kind"][names[0]] == kind,
            f"missing or ambiguous private {kind} {module}:{short}")
    return names[0]


def proof_paths(data, claims, owners):
    for c in claims:
        q = c["theorem"]
        require(data["owners"].get(q) == {owners[q]}, f"wrong owner for {q}")

    def owner(module, names, kind="definition"):
        for name in names.split():
            require(data["owners"].get(name) == {module} and data["kind"][name] == kind,
                    f"wrong owner or kind for {name}")

    owner("Twenty", "Twenty.Row Twenty.Family Twenty.Packing Twenty.Opt "
                    "Twenty.AllSum Twenty.HasOddTest Twenty.Relabel")
    owner("TwentyCap", "Twenty.through Twenty.other")
    owner("TwentyBase", "Twenty.degAt Twenty.coDeg Twenty.highs Twenty.groupAt Twenty.fullPts Twenty.lows")
    owner("TwentyBase", "Twenty.Near Twenty.Star Twenty.Quartet", "other")
    owner("TwentyDeficit", "Twenty.deficient")
    owner("TwentyData", "Twenty.plainCode Twenty.mixedCode Twenty.blocked")
    owner("TwentyClient", "ReadTwenty.Verdict")
    owner("ThirtyClient", "ReadShort.Verdict")
    owner("SharpClient", "ReadSharp.Verdict")

    def resolve(token):
        if ":" in token:
            return private_name(data, *token.split(":"))
        require(data["kind"].get(token) == "theorem", f"no theorem {token}")
        return token

    body = data["tags"]["BODY"]
    paths = [route(body, resolve(source), resolve(target))
             for source, targets in STAGES.items() for target in targets]
    seen = reach(body, ROOTS)
    require({c["theorem"] for c in claims} <= seen and {resolve(s) for s in STAGES} <= seen,
            "claim or witness disconnected from the conclusions")
    # checkPrefix also occurs in the type of the lemma which prepends rows.
    used = reach(data["tags"]["USED"], ["Twenty.plain_opt", "Twenty.mixed_opt",
                                         "Twenty.mixed_sum", "Twenty.blocked_size"])
    for stem in ("checkPrefix", "rowSet", "maskRow", "stripBit", "commonRows", "odd123",
                 "even123", "selected"):
        require(private_name(data, "TwentyData", stem, "definition") in used,
                f"disconnected data definition {stem}")
    return paths
