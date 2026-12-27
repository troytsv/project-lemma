"""Independent literal experiments and small countertests for the replay itself."""
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
import sys

import checks
from lean_tools import FORMAL, PROBLEM, digest, require, run


def rejects(label, expected, fun, *args):
    try:
        fun(*args)
    except ValueError as error:
        require(expected in str(error), f"{label} failed for a different reason: {error}")
        return
    raise ValueError(f"{label} was accepted")


EXAMPLES = ("literal", "wide_test", "physical", "two", "three", "column_control", "three_four",
            "median_rows", "bin_rows")


def example_log(name):
    return "example-" + name + ".log"


def distinct_logs(names):
    seen = set()
    for name in names:
        require(name.casefold() not in seen, f"case-insensitive log collision: {name}")
        seen.add(name.casefold())
    return set(names)


def log_plan(modules):
    # A cached check may have no module transcripts. Test all output names first.
    rejects("case-only duplicate", "log collision", distinct_logs, ["Physical.log", "physical.log"])
    return distinct_logs(["bridges.log", "median/shapes.log", "median/apply.log", "median/edits.log",
                          "assignment/shapes.log", "assignment/apply.log", "assignment/edits.log",
                          "growth/shapes.log", "growth/apply.log", "growth/edits.log", "tracks.log",
                          "extension/shapes.log", "apply.log",*(m + ".log" for m in modules), "statement.log", "referee.log",
                          "route.log", "edits.log", "shapes.log", *map(example_log, EXAMPLES)])


def source_tests(imports, claims, edits, table, known, programs, track_edits, track_table,
                 median_edits, median_table, assignment_edits, assignment_table):
    from referee_statements import render
    # A soft wrap following 'shaken' makes a syntactically invalid Lean let.
    clause = "let P := LatinGrid.shaken (LatinGrid.stack e z) ω;"
    current = render(PROBLEM, imports, claims)
    old = deepcopy(claims)
    [price] = [c for c in old if c["id"] == "expected-price"]
    price["type"] = price["type"].replace("\n" + clause, " " + clause)
    require(current.count(clause) == 1 and clause not in render(PROBLEM, imports, old),
            "let wrapping boundary changed")
    require([c["type"].split() for c in old] == [c["type"].split() for c in claims],
            "non-whitespace change to price")
    short = deepcopy(table)
    short["expanded_only"].pop()
    rejects("missing controlled case", "partition", checks.partition, claims[:124], edits, short)
    broken = deepcopy(edits)
    index = {c["id"]: c for c in broken}
    left, right = (index["uniform-cubic-" + n] for n in ("8", "9"))
    left["type"] = right["type"]
    rejects("duplicate term under a different ID", "repeated variant", checks.partition, claims[:124], broken, table)
    # This alteration would keep the same declaration, label and printed match status.
    left["type"] = left["type"].replace("6 / Real.pi", "7 / Real.pi", 1)
    rejects("wrong expanded term", "Shapes: case or term drift", checks.plans, claims[:124], broken, table, known)
    broken = deepcopy(edits)
    index = {c["id"]: c for c in broken}
    a, b = index["limit-fixed-height-5"], index["limit-fixed-height-6"]
    a["type"], b["type"] = b["type"], a["type"]
    rejects("swapped controlled terms", "extension/Shapes: case or term drift",
            checks.plans, claims[:124], broken, table, known)
    short = deepcopy(table)
    short["full"].pop()
    rejects("lost comparison", "partition", checks.partition, claims[:124], edits, short)
    lost = deepcopy(track_table)
    lost["expanded_only"].pop()
    rejects("missing growth case", "partition", checks.growth_plans,
            claims[124:130], track_edits, lost, known)
    wrong = deepcopy(track_edits)
    a, b = wrong[2], wrong[3]
    a["type"], b["type"] = b["type"], a["type"]
    rejects("swap growth terms", "growth/Shapes: case or term drift", checks.growth_plans,
            claims[124:130], wrong, track_table, known)
    for build, positives, changes, controls, key in (
            (checks.median_plans, claims[130:136], median_edits, median_table, "median"),
            (checks.assignment_plans, claims[136:], assignment_edits, assignment_table, "assignment")):
        short = deepcopy(controls)
        short["apply"].pop()
        rejects("missing application " + key, "partition", build, positives, changes, short, known)
        wrong = deepcopy(changes)
        a, b = wrong[-1], wrong[-2]
        a["type"], b["type"] = b["type"], a["type"]
        rejects("swapped " + key + " terms", key + "/Shapes: case or term drift",
                build, positives, wrong, controls, known)
    require(len(programs) == 13, "program set")
    for name, (_, lines) in programs.items():
        if name.rsplit("/", 1)[-1] == "Apply":
            continue
        checks.exact_output("\n".join(lines) + "\n", lines, name)
        for wrong in (lines[:-1], lines + lines[:1], [lines[1], lines[0]] + lines[2:],
                      lines[:-1] + ["deterministic timeout"], lines[:-1] + ["unexpected token"]):
            rejects(name, "first discrepancy", checks.exact_output, "\n".join(wrong), lines, name)


def application_tests(text, cases, seal):
    checks.check_applications(text, cases, seal)
    pos, column, name, prop = cases[0]
    start = f"Apply.lean:{pos}:{column}: error: Type mismatch"
    for replacement in (start.replace(str(column), str(column+1)), start.replace("Type mismatch", "timeout")):
        rejects("diagnostic substitution", "location or diagnostic", checks.check_applications,
                text.replace(start, replacement, 1), cases, seal)
    rejects("wrong expected type", "wrong term", checks.check_applications,
            text.replace(prop, prop + "_other", 1), cases, seal)
    rejects("wrong inferred type", "transcript changed", checks.check_applications,
            text.replace("has type\n  ", "has type\n  False ∨ ", 1), cases, seal)
    rejects("unexpected diagnostic", "record count", checks.check_applications, text + text, cases, seal)


def rounded_examples():
    # Independent cyclic rows, using positions read from the displayed permutations.
    n, a = 21, Fraction(1, 2)
    lo = 6 / Fraction(63, 20)**2
    hi = 6 / Fraction(25, 8)**2
    require(10 < a*n < 11 and max(9, 3/a, 2/(lo-a)) <= n, "rounding hypotheses")
    for k, expected in ((10, 18068), (11, 19400)):
        rows = [[(i+j) % n for j in range(n)] for i in range(k)]
        require(all(sorted(row) == list(range(n)) for row in rows)
                and all(len(set(col)) == k for col in zip(*rows)), "column or row failure")
        score = sum(abs(sum(abs(r.index(x) - r.index(y)) for r in rows) - Fraction(k*(n+1), 3))
                    for x, y in combinations(range(n), 2))
        require(score == Fraction(expected, 3) and score >= (hi-a)*n**3/24, "rounded sample")
        print("PASS cyclic rounding", k, n, "I", score)
    a = Fraction(3, 5)
    require(14 < 24*a < 24*lo < 24*hi < 15 and 24 < 2/(hi-a), "rounding boundary")


def literal_tests(env, out):
    rounded_examples()
    tests = {
        "literal": ("display 2x10 504 mistaking positions for entries 480",
                    "PASS literal arrays, complete small shakes at fixed paths, selected larger arrays"),
        "wide_test": ("3I: 156 inverted: 132", "PASS literal broad controls"),
        "physical": ("histogram [('16/3', 96), ('20/3', 48), ('8', 24), ('8/3', 48)]",
                     "factor two 16/3 32/3", "cyclic 5 9 I 580/3", "cyclic 14 24 I 36460/3",
                     "cyclic 15 24 I 12760", "enclosure for (1a) -1676/147 -132/625",
                     "PASS 216 legal 2x4, signed factor, cuts, column clash, 3x7, 5x9, 14x24, 15x24"),
        "two": ("n=3 Latin=12 A=4/3 f=4/81", "n=5 Latin=5280 A=8 f=8/125",
                "PASS k=2, 12 width pairs, 1780 words; orientation, singleton and diagonal controls"),
        "three": ("N=1 n=4 words=1 repeats=1 ordered_ideal=24 mean_normalized=1/8",
                  "PASS k=3, 15 non-Latin parent/width cases, 10062 words, unmerged tail, blind shifts and omitted diagonal rejected"),
        "column_control": ("2x2 raw/Latin counts fixed=2/1 labeled=4/2 min raw 0 = min Latin 0",
                           "3x4 raw/Latin counts fixed=576/24 labeled=13824/576 min raw 2 < min Latin 4",
                           "4x4 raw/Latin counts fixed=13824/24 labeled=331776/576 min raw 8/3 < min Latin 16/3",
                           "PASS six sizes, strict inclusion at equal 2x2 minima, 3x4 score 4 vs wrong 8"),
        "three_four": ("any [(2, 1152), (4, 2592), (6, 5952), (8, 3456), (10, 576), (12, 96)]",
                       "Latin [(4, 288), (8, 288)]",
                       "PASS labeled 3x4 raw < Latin; parity, row sums and inverse positions"),
        "median_rows": ("PASS even Latin rows and inverse-orientation control",
                        "PASS odd Latin rows and zero-median control",
                        "PASS general layouts, width-one boundary and finite width correction"),
        "bin_rows": ("bin geometry 24 sum twice bills 123992 diagonal 4896 max twice movement 7",
                     "bin geometry 26 sum twice bills 165808 diagonal 6000 max twice movement 7",
                     "PASS sparse cyclic neighbor and repeated-row capacity obstruction"),
    }
    require(tuple(tests) == EXAMPLES, "example suite names")
    for name, anchors in tests.items():
        path = FORMAL / (name + ".py")
        text = run([sys.executable, "-I", "-B", "-X", "utf8", path], out, env, out / example_log(name))
        require(all(text.count(anchor) == 1 for anchor in anchors) and text.rstrip().endswith(anchors[-1]),
                f"{name}: missing, extra or altered example")
        if name in ("literal", "wide_test"):
            require(digest(path) in text.splitlines()[0], name)
        print("PASS", name, anchors[0], flush=True)


def audit_tests(raw, graph_text, spec, pins, claims, declarations, track_text, bridge_text):
    # Neither a correct total nor the presence of all root closures is enough.
    for src, dst in [("LatinGrid.Strip.paint", "LatinGrid.realize_bins"),
                     ("LatinFloor.endpoint_bound", "LatinFloor.recentered"),
                     ("LatinLimit.fixed_height", "LatinLimit.converges")]:
        graph = {}
        altered = []
        found = False
        for line in graph_text.splitlines():
            if line.startswith("EDGE\t"):
                _, node, *children = line.split("\t")
                if node == src:
                    children.remove(dst)
                    found = True
                    line = "\t".join(["EDGE", node] + children)
                graph[node] = [x for x in children if x]
            altered.append(line)
        require(found and all(len(checks.reachable(graph, root)) == detail["count"]
                              for root, detail in spec["roots"].items()),
                "countertest must keep all root counts unchanged")
        rejects(src, "missing direct step", checks.check_graph, "\n".join(altered), spec)
    renamed = graph_text.replace("'LatinFloor.room_four' depends on axioms:",
                                 "'LatinFloor.wrong' depends on axioms:")
    rejects("misnamed axiom entry", "route axiom coverage", checks.check_graph, renamed, spec)
    bad = deepcopy(spec)
    bad["roots"]["LatinLimit.converges"]["required"].append("LatinLimit.lower_constant")
    rejects("incorrect dependency", "missing step", checks.check_graph, graph_text, bad)
    start = "EDGE\tLatinLimit.moving_height\t"
    damaged = []
    for line in track_text.splitlines():
        if line.startswith(start):
            parts = line.split("\t")
            parts.remove("LatinLimit.row_comparison")
            line = "\t".join(parts)
        damaged.append(line)
    rejects("missing comparison in growth", "incorrect closure LatinLimit.moving_height",
            checks.check_graph, "\n".join(damaged), spec["growth"], True)
    bad = deepcopy(spec["growth"])
    bad["roots"]["LatinLimit.moving_height"]["required"].append("LatinLimit.uncorrected_fails")
    rejects("growth cannot use the numerical example", "missing step",
            checks.check_graph, track_text, bad, True)
    for src, dst in (("LatinLimit.fixed_twelfth", "LatinLimit.twelfth"),
                     ("LatinGrid.Strip.assignment", "LatinGrid.Strip.capacity_risk")):
        key = "EDGE\t" + src + "\t"
        changed = []
        for line in bridge_text.splitlines():
            if line.startswith(key):
                parts = line.split("\t")
                parts.remove(dst)
                line = "\t".join(parts)
            changed.append(line)
        rejects("broken " + src, "incorrect closure " + src, checks.check_graph,
                "\n".join(changed), spec["bridges"], False, True)
    for root, wrong in (("LatinLimit.twelfth", "LatinLimit.converges"),
                        ("LatinGrid.Strip.assignment", "LatinGrid.Strip.paint")):
        bad = deepcopy(spec["bridges"])
        bad["roots"][root]["required"].append(wrong)
        rejects("unrelated step under " + root, "missing step", checks.check_graph,
                bridge_text, bad, False, True)
    lines = raw.splitlines()
    args = (pins, claims, declarations)
    rejects("dropped linked record", "linked reports", checks.check_referee,
            "\n".join(lines[:-2] + lines[-1:]), *args)
    require(lines[0].endswith("propext"), "first axiom row")
    rejects("unapproved axiom", "Unapproved", checks.check_referee,
            raw.replace(lines[0], lines[0] + ", Unapproved"), *args)
    rejects("doubled module", "compiled declarations", checks.check_referee,
            raw.replace("REFEREE_MODULE AngleControl 4", "REFEREE_MODULE AngleControl 4\nREFEREE_MODULE AngleControl 4"),
            *args)
    rejects("wrong growth count", "compiled declarations", checks.check_referee,
            raw.replace("REFEREE_MODULE LimitTracks 9", "REFEREE_MODULE LimitTracks 8"), *args)
    for module, count in (("MedianLimit", 9), ("StripWitness", 2)):
        mark = "REFEREE_MODULE " + module + " "
        rejects("wrong count " + module, "compiled declarations", checks.check_referee,
                raw.replace(mark+str(count), mark+str(count-1)), *args)
    print("PASS missing direct steps, axiom and coverage regressions", flush=True)
