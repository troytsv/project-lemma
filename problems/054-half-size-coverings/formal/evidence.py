"""Check the twelve covering modules against the independent referee and dependency walk.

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


ROOTS = tuple("BinaryCover." + n for n in (
    "baseline", "construction", "Nearby.lower", "exampleLower", "exampleUpper", "exampleCharge",
))


def proof_paths(data, claims, owners):
    q = {c["id"]: c["theorem"] for c in claims}
    for theorem in q.values():
        require(data["owners"].get(theorem) == {owners[theorem]}, f"wrong owner for {theorem}")
    for module, names in {
        "HalfBlocks": ["Serves", "Bound", "cubic"],
        "RowBudget": ["Separate", "Within", "Budget"],
        "BinaryGroups": ["response", "exceptions"],
        "RowSpan": ["Covering", "System.Exact", "System.edits", "System.Free", "System.hull"],
        "RowPairs": ["System.near", "System.Paid"],
        "Realization": ["System.Drawn", "Nearby"],
    }.items():
        for name in names:
            require(data["owners"].get("BinaryCover." + name) == {module}, f"missing definition {name}")
    # Only paths through proof bodies count. Each target is a separate contract.
    stages = {
        "baseline": ["half"],
        "half": ["strict-half", "link"],
        "strict-half": ["link"],
        "near-upper": ["dyadic", "realize-dyadic"],
        "dyadic": ["disjoint", "group-choice", "realize-dyadic", "ordinary"],
        "disjoint": ["transfer", "one-omission"],
        "transfer": ["exceptions", "row-size"],
        "row-size": ["single-group"],
        "one-omission": ["inflate"],
        "realize-dyadic": ["realize"],
        "realize": ["through", "missing"],
        "example-lower": ["strict-half", "link"],
        "example-upper": ["example-plan", "realize", "ordinary"],
        "example-plan": ["transfer", "local-cover"],
        "local-cover": ["join", "inflate"],
        "example-charge": ["separate"],
        "separate": ["price-sum"],
        "price-sum": ["moment", "local-price"],
        "local-price": ["missing", "link"],
        "near-lower": ["shared"],
        "shared": ["edits"],
        "edits": ["wrong-size", "actual"],
        "wrong-size": ["half"],
        "actual": ["energy-share", "heavy", "packing"],
        "energy-share": ["moment"],
        "heavy": ["prefix", "advance", "retain"],
        "retain": ["free", "short-hull"],
        "prefix": ["capture", "advance", "balance"],
        "packing": ["meeting"],
        "meeting": ["balance"],
        "balance": ["capture", "advance", "short-hull"],
        "capture": ["free"],
        "short-hull": ["hull"],
        "advance": ["free"],
    }
    body = data["tags"]["BODY"]
    paths = [route(body, q[a], q[b]) for a, targets in stages.items() for b in targets]
    require(set(q.values()) == set(ROOTS) | {p[-1] for p in paths}, "unmapped contract")
    require(set(q.values()) <= reach(body, ROOTS), "proof disconnected from the six conclusions")
    return paths
