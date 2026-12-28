"""Check the imported declarations, dependency edges and the two statement passes."""
from collections import Counter, defaultdict
from hashlib import sha256
from io import StringIO
import json
from sys import intern

from buildproof import FORMAL, PROBLEM, ROOT, digest, require
import spine

LIBS = set("Init Lean Lake Std Mathlib Aesop Qq Batteries ImportGraph Plausible ProofWidgets LeanSearchClient".split())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GRAPH = ("TYPE", "BODY", "USED", "ROOT")
EXPECTED = {n: set(row) for n, row in json.loads((FORMAL / "aliases.json").read_bytes()).items()}


def check_reader(log, doc, claims):
    """Require the complete direct check, module pass and check against Statement.lean."""
    lines = iter(log.splitlines())
    reports = (FORMAL / "reports.txt").read_text(encoding="utf-8").splitlines()
    require(len(reports) == 2 * len(claims) == 56, "missing expected axiom reports")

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
    take("PASS module axiom audit | 531 modules | 20992 kernel declarations")
    sheet = PROBLEM / "Statement.lean"
    take(f"STATEMENT {sheet.relative_to(ROOT).as_posix()} | sha256={digest(sheet)}")
    check_reports()
    take("PASS statement contracts | 28 exact theorem types")
    require(next(lines, None) is None, "trailing referee material")


def put(table, key, value):
    require(key not in table, f"repeated field {key}")
    table[key] = value


def add(values, key):
    require(key not in values, f"repeated element {key}")
    values.add(key)


def owners_match(owners):
    require({n: names for n, names in owners.items() if len(names) > 1} == EXPECTED,
            "wrong owners of repeated declarations")


def alias(name, module, chosen, report):
    require(module in EXPECTED[name] and chosen in EXPECTED[name], f"wrong module {name}")
    require(report == [chosen, "true", "true"], f"expression mismatch {name} in {module}")


def walk(log, doc):
    """Decode every record emitted by checks/joint/Inventory.lean.in."""
    modules, observed, flags = set(doc["proof"]), set(), set()
    counts, canon, kind, upstream, checks = {}, {}, {}, {}, {}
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
            elif role == "CHECKED":
                require(len(args) == 4, token)
                put(checks, (token, args[0]), args[1:])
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
    require(flags <= owners.keys() and len(flags) == 56 and all(
        n.endswith(("._unsafe_rec", ".ctorIdx._impl")) and kind[n] == "definition" for n in flags),
        "unexpected compiler implementations")
    owners_match(owners)
    require(checks.keys() == {(n, m) for n, g in EXPECTED.items() for m in g}, "alias coverage")
    for (n, m), report in checks.items():
        require(kind[n] == "theorem", n)
        alias(n, m, canon[n], report)
    require(final == [len(owners), Counter(kind.values())["theorem"], len(upstream), len(checks)]
            == [20976, 12186, 1444, 29], "unexpected inventory totals")
    external = set()
    for n, refs in tags["USED"].items():
        both = tags["TYPE"][n] | tags["BODY"][n]
        require(both <= refs and all(m in owners for m in refs), f"unresolved project reference at {n}")
        require(both == refs or kind[n] == "other", f"unaccounted term reference at {n}")
        external.update(tags["ROOT"][n])
    require(external == upstream.keys() and set(kind).isdisjoint(upstream), "unaccounted library input")
    return dict(counts=counts, observed=observed, owners=dict(owners), canon=canon, tags=tags,
                kind=kind, flags=flags, upstream=upstream, checks=checks, final=final)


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
    reports = (FORMAL / "reports.txt").read_text(encoding="utf-8").splitlines()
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
    for leaf in ("threshold", "design"):
        require(results["Capacity16." + leaf]["axioms"] == sorted(AXIOMS), leaf)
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


def graph_checks(data, claims):
    """Exercise protections separately, retaining the real graph as a positive control."""
    tags, owners = data["tags"], data["owners"]
    names = spine.verify(tags["BODY"], tags["TYPE"], owners)
    require(len(spine.negatives(tags["BODY"], tags["TYPE"], owners)) == 2, "missing severed edges")

    def reject(check, *args):
        try:
            check(*args)
        except ValueError:
            return
        raise ValueError("accepted altered evidence")

    n, m = "Column.cost.eq_1", "PSMasks"
    reject(alias, n, m, data["canon"][n], [data["canon"][n], "true", "false"])
    missing = dict(owners)
    missing[n] = missing[n] - {m}
    reject(owners_match, missing)
    altered = dict(tags["USED"])
    top = "Capacity16.threshold"
    altered[top] = altered[top] | {min(data["flags"])}
    reject(attest, {**data, "tags": {**tags, "USED": altered}}, claims)
    return names
