"""Evaluate a finished Lean invocation, separately from starting it."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re

from buildproof import FORMAL, PROBLEM, ROOT, digest, imports, reach, require

AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
AX_LINE = re.compile(r"^'(.+)' (?:depends on axioms: \[(.+)\]|does not depend on any axioms)$")
ERROR = re.compile(r"^(\w+)\.lean:(\d+):(\d+): error: (.+)$", re.M)
BAD = ("timeout", "sorryax", "stack overflow", "maximum heartbeats", "maximum recursion depth",
       "unknown constant", "unknown identifier", "unrecognized option", "memory_exception", "memory exception",
       "out of memory", "unsolved goals", "interrupted", "warning:", "declaration uses 'sorry'",
       "file not found", "object file", "declaration has metavariables", "panic", "exception: ")
ROOTS = ("JointResult", "JointRays", "LatinRoundRay")
GROUPS = ("threshold", "proportions", "rounding")


def canonical(text):
    """Ignore traversal order of graph records only. Preserve multiplicities and diagnostics."""
    ordered, sets = [], []
    for line in text.splitlines():
        if line.startswith("EDGE\t"):
            key, name, *kids = line.split("\t")
            sets.append((key, name, sorted(kids)))
        elif line.startswith("EDGE ") and " [" in line:
            name, rest = line[5:].split(" [", 1)
            require(rest.endswith("]"), "truncated edge")
            sets.append(("EDGE ", name, sorted(rest[:-1].split(", "))))
        elif line.startswith("LINK "):
            name, _, rest = line[5:].partition(" ")
            sets.append(("LINK", name, sorted(rest.split(","))))
        elif line.startswith(("LOCAL [", "INPUT [")):
            kind, items = line.split(" ", 1)
            d = json.loads(items)
            sets.append((kind, *d[:-1], sorted(d[-1])))
        elif line.startswith(("LISTED ", "REFEREE_MODULE ")):
            sets.append(("counts", line))
        else:
            ordered.append(line)
    return sha256(json.dumps([ordered, sorted(sets)], separators=(",", ":")).encode()).hexdigest()


def check_log(key, spec, log, rc, markers):
    tag = key.split("/")[1]
    require(rc == int(spec["errors"] > 0), f"wrong exit {rc} for {key}")
    low = log.casefold()
    require(not any(t in low for t in BAD), f"invalid diagnostic in {key}")
    errs = ERROR.findall(log)
    require(log.count("error:") == len(errs) == spec["errors"], f"error count {key}")
    require(len({(a, b, c) for a, b, c, h in errs}) == len(errs), f"duplicate failure {key}")
    for name, line, col, title in errs:
        require(tag == name and (title == "Type mismatch" or
                title.endswith(" does not have the independently specified proposition")),
                f"{key} unexpected failure at {line}:{col}")
    require(markers == spec.get("direct"), f"wrong direct comparison markers for {key}")
    require(canonical(log) == spec["transcript"], f"diagnostic or graph changed in {key}")
    labels = set()
    for line in log.splitlines():
        m = AX_LINE.fullmatch(line)
        if m:
            require(not m[2] or set(m[2].split(", ")) <= AXIOMS, f"unexpected axiom in {key}")
            labels.add(m[1])
        else:
            require("depends on axioms:" not in line, f"unexpected axiom format in {key}")
    return labels


def graph(log, doc, group):
    modules = set(doc[group] if group != "joint" else doc["proof"])
    modules_seen, rows, kinds = {}, defaultdict(dict), {}
    total = None
    for line in log.splitlines():
        label, raw = line.split(" ", 1)
        if label == "INPUT":
            m, parents = json.loads(raw)
            require(m in modules and m not in modules_seen, f"wrong module {m}")
            require(parents == [x for x in doc["imports"][m] if x in modules], f"wrong imports of {m}")
            modules_seen[m] = 0
        elif label == "LOCAL":
            m, name, kind, deps = json.loads(raw)
            require(m in modules_seen and m not in rows[name] and kinds.setdefault(name, kind) == kind,
                    f"owner or kind of {name} inconsistent")
            modules_seen[m] += 1
            require(len(deps) == len(set(deps)), f"duplicate dependency of {name}")
            rows[name][m] = set(deps)
        else:
            require(label == "TOTAL" and total is None, "unexpected closure output")
            total = list(map(int, raw.split()))
    require(modules_seen == {m: doc["declarations"][m] for m in modules}, f"wrong declarations in {group}")
    require(total[:2] == [sum(modules_seen.values()), len(rows)] and total[2] > 0, f"invalid totals in {group}")
    must = {n: set.intersection(*owners.values()) for n, owners in rows.items()}
    may = {n: set.union(*owners.values()) for n, owners in rows.items()}
    for n in rows:
        require(may[n] <= rows.keys(), f"missing dependency of {n}")
        if len(rows[n]) > 1:
            require(kinds[n] == "theorem" and must[n] == may[n], f"differing repeated theorem {n}")
    return rows, kinds, must, may


def check_routes(graphs, paths, doc, claims):
    joint = graph(graphs["joint"], doc, "joint")
    rows, kinds, must, may = joint
    for family in ["standard", "rounded"]:
        sub = graph(graphs[family], doc, family)
        subset = set(doc[family])
        require({n: {m: v for m, v in owners.items() if m in subset}
                 for n, owners in rows.items() if subset & owners.keys()} == sub[0],
                f"different {family} graph in larger environment")
    required = paths["required"]
    public = {x["theorem"] for x in claims}
    require(required.keys() == public and len(public) == 29, "missing public route")
    require({n for n in rows if n.startswith("LatinCutoff.")} == {n for n in public if n.startswith("LatinCutoff.")},
            "cutoff wrapper inventory")
    report = {}
    for root, targets in required.items():
        require(kinds[root] == "theorem" and len(rows[root]) == 1, f"not a unique theorem {root}")
        yes = reach(must, [root])
        possible = reach(may, [root])
        require(set(targets) <= yes, f"missing links for {root}: {sorted(set(targets) - yes)}")
        if root.startswith("LatinCutoff."):
            require(rows[root].keys() <= set(ROOTS[:2]), f"wrong wrapper {root}")
            require("LatinSelect.RestrictionRate" not in possible, "conditional shortcut")
            require(all(rows[n].keys() & set(doc["main"]) for n in possible), f"control reached by {root}")
            if "JointRays" in rows[root]:
                require(not ({"LatinBridge.ordered_join", "LatinSelect.Estimate14", "LatinSelect.CopyRate"}
                             & possible), f"unexpected rate input for {root}")
        else:
            require(root.startswith("LatinRound."), root)
            if root == "LatinRound.slope":
                require(not targets and possible == {root}, "the rounding slope must be independent")
            require(not any(n.startswith(("LatinEnergy.Probe.", "LatinStrict.Checks.", "LatinBetween.Probe."))
                            for n in possible), f"probe route for {root}")
            if root == "LatinRound.producer":
                require(not ({"LatinGrowth.Stage", "LatinGrowth.Forecast", "LatinGrowth.Forecast.for_layout",
                             "LatinGrowth.arranged", "LatinGrowth.rawScore", "LatinSelect.score",
                             "LatinActual.rounded"} & possible), "producer depends on a consumer")
        report[root] = [len(targets), len(yes), len(possible)]
    return report


def reader_inputs(proof, batch):
    from referee_statements import check_statement, render
    statement, roots, claims = check_statement(PROBLEM)
    require(roots == list(ROOTS) and statement == PROBLEM / "Statement.lean" and not statement.is_symlink(),
            "incorrect statement roots or location")
    require(statement.read_bytes() == render(PROBLEM, roots, claims).encode(), "statement bytes differ")
    changes = json.loads((FORMAL / "alterations.json").read_bytes())
    mode_table = json.loads((FORMAL / "alteration-modes.json").read_bytes())
    methods = mode_table["additional"]
    full = batch["groups"]
    require(claims == sum([full[n]["positive"] for n in GROUPS], []) and len(claims) == 29,
            "combined claims do not match their independent inputs")
    require(changes == sum([full[n]["changed"] for n in GROUPS], []) and len(changes) == 83,
            "combined alterations do not match their independent inputs")
    require(len({x["theorem"] for x in claims}) == 29 and len({x["id"] for x in claims + changes}) == 112,
            "duplicate final claim or alteration")
    require(mode_table["all"] == "controlled-unfolding" and
            Counter(methods.values()) == {"direct": 59, "application": 20,
                                         "frozen-score": 1, "structural-only": 3}, "method counts")
    require(methods.keys() == {x["id"] for x in changes} and
            {x for x in methods if methods[x] == "structural-only"} ==
            {"rate-exponent", "minimum-subsequence-pow", "endpoint-arrays-class"} and
            methods["uniform-minimizer-direction"] == "frozen-score", "wrong alteration methods")
    for name in GROUPS:
        def read(tag):
            return (FORMAL / "checks" / name / (tag + ".lean.in")).read_text(encoding="utf-8")

        def blocks(tag):
            pieces = re.split(r"(?m)^-- ([a-z0-9-]+)\n", read(tag))
            return list(zip(pieces[1::2], pieces[2::2], strict=True))

        positive = {x["id"]: x for x in full[name]["positive"]}
        negative = {x["id"]: x for x in full[name]["changed"]}
        by_name = {x["theorem"]: x["id"] for x in positive.values()}
        probes = {**positive, **negative}
        good_neighbours = set()
        for tag, method in (("Shapes", None), ("Changed", "direct"), ("Applications", "application")):
            parts = blocks(tag)
            expected = [i for i in negative if methods[i] == method] if method else list(probes)
            got = []
            for i, body in parts:
                defn = re.search(r"^def \w+ : Prop := \(\n(.*?)\n\)$", body, re.M | re.S)
                require(defn and defn[1].split() == probes[i]["type"].split(), f"{tag} altered type for {i}")
                require(probes[i]["theorem"] in body, f"{tag} missing theorem for {i}")
                if tag == "Applications" and i in positive:
                    good_neighbours.add(i)
                else:
                    got.append(i)
            require(Counter(got) == Counter(expected), f"{name} {tag} coverage")
        require(good_neighbours == {by_name[x["theorem"]] for i, x in negative.items()
                                    if methods[i] == "application"}, f"{name} application neighbors")
        if name == "threshold":
            for i, key in enumerate(["cutoff-uniform-order-iff", "uniform-minimizer-direction"]):
                target = read("Direction").split(f"def Target{i} : Prop := (\n")[1].split("\n)\n")[0]
                require(target.split() == probes[key]["type"].split(), f"specialization of {key}")
    return claims


def check_reader(log, doc, claims):
    import referee
    lines = iter(log.splitlines())

    def take(expected):
        require(next(lines, None) == expected, f"missing or wrong referee line {expected[:120]}")

    def reports():
        for i, row in enumerate(claims):
            for target in (row["theorem"], f"LemmaPublicationGateExpected{i}"):
                line = next(lines, "")
                prefix = f"{row['id']} | {target} | axioms: "
                require(line.startswith(prefix) and (line[len(prefix):] == "none" or
                        set(line[len(prefix):].split(", ")) <= AXIOMS), f"invalid referee result {target}")
    reports()
    require(next(lines, "").startswith("REFEREE_REVISION "), "missing referee revision")
    take("ALLOWED_AXIOMS Classical.choice Quot.sound propext")
    for n in sorted(doc["proof"]):
        path = FORMAL / (n + ".lean")
        take(f"MODULE {n} | {path.relative_to(ROOT).as_posix()} | sha256={doc['proof'][n]}")
    for n in sorted(doc["declarations"]):
        take(f"REFEREE_MODULE {n} {doc['declarations'][n]}")
    take("PASS module axiom audit | 414 modules | 4405 kernel declarations")
    sheet = PROBLEM / "Statement.lean"
    take(f"STATEMENT {sheet.relative_to(ROOT).as_posix()} | sha256={referee.source_digest(sheet)}")
    reports()
    take("PASS statement contracts | 29 exact theorem types")
    require(next(lines, None) is None, "trailing referee material")
