"""Proof graph, formal reports and exact negative controls for the Latin rectangle calculation."""
import json
import os
import re
from hashlib import sha256

from lean_tools import FORMAL, PROBLEM, ROOT, SHARED, digest, text_digest, require, run

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SCORE = ("LatinRectangle.imbalance LatinRectangle.distance LatinRectangle.center "
         "LatinFloor.entry_score LatinFloor.energy LatinFloor.weights LatinFloor.pitch LatinFloor.wave").split()


def canonical(v):
    return (json.dumps(v, indent=2, ensure_ascii=False) + "\n").encode("utf-8")


EXTENDED_SCORE = SCORE + (
    "LatinGrid.Layout LatinGrid.Rows LatinGrid.raw LatinGrid.distanceTarget LatinGrid.rowDist "
    "LatinGrid.avg LatinGrid.tie LatinLimit.before LatinLimit.rankRow LatinLimit.loss "
    "LatinLimit.scaled LatinLimit.error").split()
BASE_IMPORTS = ["PhysicalControl", "LimitControl"]


def partition(claims, edits, table, *, growth=False, median=False, assignment=False):
    dims = (6, 20) if median else ((6, 19) if growth else (124, 259))
    if assignment:
        dims = (1, 6)
    extra_tier = growth or median or assignment
    require((len(claims), len(edits)) == dims, "input dimensions")
    meaning = {r["id"]: r for r in claims}
    by_id = {r["id"]: r for r in edits}
    require((len(meaning), len(by_id)) == dims, "duplicate label")
    seen, covered = set(), set()
    for row in edits:
        label, _, suffix = row["id"].rpartition("-")
        require(label in meaning and suffix.isdigit(), "missing positive case")
        base = meaning[label]
        require(base["theorem"] == row["theorem"], "wrong mutation target")
        pair = (row["theorem"], tuple(row["type"].split()))
        require(pair not in seen and pair[1] != tuple(base["type"].split()), "repeated variant")
        seen.add(pair)
        covered.add(label)
    require(covered == meaning.keys(), "unexercised claim")
    names = ["full", "apply", "expanded_only", "expanded"]
    require(set(table) == set(names), "schedule")
    marks = [table[name] for name in names]
    full, apply, only, extra = map(set, marks)
    sizes = [12, 8, 0, 20] if median else ([14, 3, 2, 19] if growth else [225, 27, 7, 127])
    if assignment:
        sizes = [5, 1, 0, 6]
    require([len(m) for m in marks] == sizes == [len(full), len(apply), len(only), len(extra)] and
            full | apply | only == by_id.keys() and apply | only <= extra and
            len(extra & full) == (sizes[0] if extra_tier else 93),
            "negative partition")
    tiers = ((0, dims[1], tuple(sizes[:3])),) if extra_tier else (
        (0, 132, (132, 0, 0)), (132, 202, (57, 9, 4)), (202, 259, (36, 18, 3)))
    for start, stop, quota in tiers:
        ids = {r["id"] for r in edits[start:stop]}
        require(tuple(len(ids & pool) for pool in (full, apply, only)) == quota, "tier coverage")
    for pool in names:
        require(table[pool] == [key for key in by_id if key in set(table[pool])], "changed case order")
    require(table["expanded"] == list(by_id)[(0 if extra_tier else 132):], "missing controlled cases")
    return tuple([by_id[key] for key in table[q]] for q in ("full", "apply"))


def full_program(imports, changes, total=225):
    from formal_gate import lean_source
    lines, expected = [], []
    for s in lean_source(imports, changes).splitlines():
        if s.startswith(("example ", "#print ")):
            continue
        if s.startswith("run_cmd "):
            theorem = changes[len(expected)]["theorem"]
            expected.append(f"Edits.lean:{len(lines)+1}:0: error: {theorem} does not have the independently specified proposition")
        lines.append(s)
    require(len(expected) == len(changes) == total, "incomplete full comparisons")
    return "\n".join(lines) + "\n", expected


def shape_program(imports, positives, changes, definitions):
    lines = ["import Lean", *("import " + m for m in imports),
             "set_option warningAsError true", "open Lean in",
             "def expandScore (e : Expr) : CoreM Expr :=",
             "  Meta.deltaExpand e (fun n => [" + ", ".join(chr(96)*2 + s for s in definitions) + "].contains n)"]
    expected = []
    for index, row in enumerate(positives + changes):
        yes = index < len(positives)
        name, label = row["theorem"], row["id"]
        marker = f"SHAPE {'match' if yes else 'mismatch'} {label} {name}"
        ref = chr(96) * 2
        lines.extend([f"-- {label}", f"def ExactShape{index} : Prop := (", row["type"], ")",
                      "run_cmd Lean.Elab.Command.liftTermElabM do",
                      f"  let .thmInfo info ← Lean.getConstInfo {ref}{name}",
                      f'    | throwError "expected theorem {name}"',
                      f"  let .defnInfo expected ← Lean.getConstInfo {ref}ExactShape{index}",
                      f'    | throwError "missing reference {label}"',
                      "  let actual ← expandScore info.type",
                      "  let ref ← expandScore expected.value",
                      "  let same ← Lean.Meta.withTransparency .reducible (Lean.Meta.isDefEq actual ref)",
                      f'  if same == {str(yes).lower()} then IO.println "{marker}"',
                      f'  else throwError "shape differed from prediction {label}"'])
        expected.append(marker)
    require(len(positives) + len(changes) == len(expected), "controlled comparisons")
    return "\n".join(lines) + "\n", expected



def application_program(claims, changes, imports=BASE_IMPORTS, quota=(15, 27), beats=150000):
    lines = ["import " + m for m in imports]
    lines.extend(["set_option warningAsError true", f"set_option maxHeartbeats {beats}"])
    bad = []
    positives = [c for c in claims if c["theorem"] in {r["theorem"] for r in changes}]
    require((len(positives), len(changes)) == quota, "application coverage")
    for i, r in enumerate(positives + changes):
        label, name = r["id"], r["theorem"]
        prop = "LatinProbe_" + label.replace("-", "_")
        lines.extend(["-- " + label, "def " + prop + " : Prop := (", r["type"].replace("\n", " "), ")"])
        prefix = "example : " + prop + " := "
        if i >= len(positives):
            bad.append((len(lines) + 1, len(prefix), name, prop))
        lines.append(prefix + "@" + name)
    return "\n".join(lines) + "\n", bad


def check_applications(actual, cases, seal):
    reports = re.split(r"(?=^Apply\.lean:)", actual, flags=re.M)
    require(len(reports) == len(cases) + 1 and reports[0] == "", "application record count")
    for report, (line, column, name, prop) in zip(reports[1:], cases, strict=True):
        start = f"Apply.lean:{line}:{column}: error: Type mismatch\n  "
        require(report.startswith(start), "application location or diagnostic")
        pattern = (r"@?" + re.escape(name) + r"\nhas type\n.+\nbut is expected to have type\n  "
                   + re.escape(prop) + r"\n")
        require(re.fullmatch(pattern, report[len(start):], re.S) is not None, f"wrong term for {prop}")
    require(text_digest(actual) == seal, "application transcript changed")


def plans(claims, edits, table, known):
    direct, apply = partition(claims, edits, table)
    programs = {
        "Shapes": shape_program(BASE_IMPORTS, claims[79:105], edits[132:202], SCORE),
        "extension/Shapes": shape_program(BASE_IMPORTS, claims[105:], edits[202:], EXTENDED_SCORE),
        "Apply": application_program(claims, apply),
        "Edits": full_program(BASE_IMPORTS, direct),
    }
    return sealed_cases(programs, known)


def growth_plans(claims, edits, table, known):
    direct, apply = partition(claims, edits, table, growth=True)
    imports = ["LimitTracks"]
    programs = {
        "growth/Shapes": shape_program(imports, claims, edits, ["LatinFloor.entry_score", "LatinLimit.error"]),
        "growth/Apply": application_program(claims, apply, imports, (3, 3)),
        "growth/Edits": full_program(imports, direct, 14),
    }
    return sealed_cases(programs, known)


def median_plans(claims, edits, table, known):
    direct, apply = partition(claims, edits, table, median=True)
    imports = ["MedianLimit"]
    expand = EXTENDED_SCORE + ["LatinMedian.cutEnergy"]
    programs = {
        "median/Shapes": shape_program(imports, claims, edits, expand),
        "median/Apply": application_program(claims, apply, imports, (6, 8), 425000),
        "median/Edits": full_program(imports, direct, 12),
    }
    return sealed_cases(programs, known)


def assignment_plans(claims, edits, table, known):
    direct, apply = partition(claims, edits, table, assignment=True)
    imports = ["StripWitness"]
    expand = ["LatinGrid.Layout", "LatinGrid.bill", "LatinGrid.Strip.shifts", "LatinGrid.Strip.shift",
              "LatinGrid.Coin"]
    programs = {
        "assignment/Shapes": shape_program(imports, claims, edits, expand),
        "assignment/Apply": application_program(claims, apply, imports, (1, 1), 250000),
        "assignment/Edits": full_program(imports, direct, 5),
    }
    return sealed_cases(programs, known)


def sealed_cases(programs, known):
    for name, (source, expected) in programs.items():
        require(text_digest(source) == known[name + ".lean"], f"{name}: case or term drift")
        if name.rsplit("/", 1)[-1] != "Apply":
            require(text_digest("\n".join(expected) + "\n") == known[name.lower()+".log"],
                    f"{name}: marker drift")
    return programs


def exact_output(actual, wanted, label):
    if actual.splitlines() != wanted:
        found = actual.splitlines()
        idx = next((n for n, (a,b) in enumerate(zip(found,wanted)) if a != b),min(len(found),len(wanted)))
        raise ValueError(f"{label}: expected {len(wanted)} lines, received {len(found)}, "
                         f"first discrepancy {idx+1}: {found[idx:idx+1]} vs {wanted[idx:idx+1]}")


def run_negatives(cmd, env, out, programs, known):
    for key, (source, expected) in programs.items():
        path = out / (key + ".lean")
        if path.parent != out and not path.parent.exists():
            path.parent.mkdir(exist_ok=False)
        with path.open("xb") as f:
            f.write(source.encode("utf-8"))
        limit = {"Apply": 34, "Edits": 230, "growth/Apply": 10, "growth/Edits": 21,
                 "median/Apply": 38, "median/Edits": 38, "assignment/Apply": 6,
                 "assignment/Edits": 10}.get(key)
        opts = [] if limit is None else [f"-DmaxErrors={limit}"]
        log = out / (key.lower() + ".log")
        text = run([*cmd, *opts, path.name], path.parent, env, log, int(limit is not None))
        if path.name == "Apply.lean":
            check_applications(text, expected, known[key.lower() + ".log"])
        else:
            exact_output(text, expected, key)
    print("PASS 256 full negative diagnostics | 39 term mismatches with 25 positive neighbors | "
          "9 controlled-only negatives", flush=True)
    print("PASS controlled unfolding 26+19+6+6+1 positive, 70+57+19+20+6 negative | 124 full overlaps", flush=True)


def reachable(graph, start):
    seen, stack = set(), [start]
    while stack:
        name = stack.pop()
        require(name in graph, f"missing graph entry {name}")
        if name not in seen:
            seen.add(name)
            stack.extend(graph[name])
    return seen


def check_graph(text, spec, growth=False, median=False):
    if median:
        nroots, nprinted, size, src = 7, 13, 703, "MedianRoutes.lean.in"
    elif growth:
        nroots, nprinted, size, src = 4, 11, 234, "TrackRoutes.lean.in"
    else:
        nroots, nprinted, size, src = 12, 33, 828, "RouteCheck.lean.in"
    graph, counts, printed, total = {}, {}, {}, None
    for line in text.splitlines():
        if line.startswith("EDGE\t"):
            _, name, *edges = line.split("\t")
            require(name not in graph, f"duplicate node {name}")
            if edges == [""]:
                edges = []
            require("" not in edges and len(set(edges)) == len(edges), f"malformed neighbors {name}")
            graph[name] = sorted(edges)
        elif line.startswith("ROOT "):
            _, name, count = line.split()
            require(name not in counts, f"duplicate root {name}")
            counts[name] = int(count)
        elif line.startswith("UNION "):
            require(total is None, "duplicate union")
            total = int(line.split()[1])
        elif "depends on axioms:" in line:
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]", line)
            require(match is not None and match[1] not in printed, "bad or repeated route axiom entry")
            printed[match[1]] = set(match[2].split(", "))
            require(printed[match[1]] <= AXIOMS, f"disallowed route axiom {line}")
        elif "warning:" in line or "error:" in line:
            raise ValueError(line)
    require(counts.keys() == spec["roots"].keys() and len(counts) == nroots, "root list")
    driver = (FORMAL / src).read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", driver, re.M)
    require(len(names) == len(printed) == nprinted and names == spec["printNames"] and set(names) == printed.keys() >= counts.keys(),
            "route axiom coverage")
    require(total == spec["vertices"] == len(graph) == size, "incorrect declaration union")
    union = set()
    for name, route in spec["roots"].items():
        seen = reachable(graph, name)
        require(counts[name] == route["count"] == len(seen), f"incorrect closure {name}")
        require(set(route["required"]) <= seen, f"missing step under {name}")
        require(set(route["excluded"]).isdisjoint(seen), f"excluded dependency under {name}")
        union |= seen
    require(union == graph.keys(), "unreachable declaration in trace")
    for name, edges in spec["direct"].items():
        require(set(edges) <= set(graph[name]), f"missing direct step from {name}")
    require(sum(map(len, graph.values())) == spec["edges"], "edge count")
    require(sha256(canonical(dict(sorted(graph.items())))).hexdigest() == spec["graphSha256"],
            "local dependency set changed")
    require(text.splitlines()[-1] == f"UNION {size}", "truncated or trailing trace")
    return counts


def check_referee(text, pins, claims, declarations, revision=None):
    # The linked and raw axiom reports must be complete and agree by name.
    lines = text.splitlines()
    n = len(claims) * 2
    require(len(pins) == len(declarations) == 106 and n == 274, "unexpected referee dimensions")
    direct, linked = lines[:n], lines[-n-1:-1]
    require(len(linked) == len(direct) == n and linked == direct, "raw and linked reports differ")
    for i, claim in enumerate(claims):
        for line, name in zip(direct[2*i:2*i+2], [claim["theorem"], f"LemmaPublicationGateExpected{i}"], strict=True):
            prefix = f"{claim['id']} | {name} | axioms: "
            require(line.startswith(prefix), f"missing {name}")
            value = line[len(prefix):]
            names = value.split(", ")
            require(value == "none" or (names == sorted(set(names)) and set(names) <= AXIOMS), line)
    if revision is None:
        revision = os.environ.get("GITHUB_SHA", "local objects; source-to-object provenance not inferred")
    middle = [f"REFEREE_REVISION {revision}", "ALLOWED_AXIOMS " + " ".join(sorted(AXIOMS))]
    label = PROBLEM.relative_to(ROOT).as_posix()
    for name in sorted(pins):
        middle.append(f"MODULE {name} | {label}/formal/{name}.lean | sha256={pins[name]}")
    for name in sorted(pins):
        middle.append(f"REFEREE_MODULE {name} {declarations[name]}")
    require(sum(declarations.values()) == 1274, "declaration inventory")
    middle.extend(["PASS module axiom audit | 106 modules | 1274 kernel declarations",
                   f"STATEMENT {label}/Statement.lean | sha256={digest(PROBLEM/'Statement.lean')}"])
    require(lines[-1] == "PASS statement contracts | 137 exact theorem types", "missing referee conclusion")
    exact_output("\n".join(lines[n:-n-1]), middle, "compiled declarations and statement")
