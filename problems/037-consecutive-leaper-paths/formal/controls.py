"""Independent literal experiments and small countertests for the replay itself."""
from copy import deepcopy
import json
import sys

import checks
import routes
from lean_tools import FORMAL, PROBLEM, digest, require, run, text_digest


def rejects(label, expected, fun, *args):
    try:
        fun(*args)
    except ValueError as error:
        require(expected in str(error), f"{label} failed for a different reason: {error}")
        return
    raise ValueError(f"{label} was accepted")


def distinct(names, kind="log"):
    seen = set()
    for name in names:
        require(name.casefold() not in seen, f"case-insensitive {kind} collision: {name}")
        seen.add(name.casefold())
    return set(names)


def example_log(name):
    return "example-" + name + ".log"


def log_plan(modules, tests):
    rejects("case-only duplicate", "log collision", distinct, ["Physical.log", "physical.log"])
    rejects("development name collision", "module collision", distinct, ["Arc", "Arc"], "module")
    require(len(distinct(["Arc", "GemArc"], "module")) == 2, "renamed modules")
    return distinct(["statement.log", "referee.log", "query.log", "wrong.log",
                     *("mod-" + m + ".log" for m in modules), *map(example_log, tests)])


def validate_sources(imports, claims, program, constraint):
    specs = json.loads((FORMAL / "specification.json").read_bytes())
    edits = json.loads((FORMAL / "alterations.json").read_bytes())
    malformed = dict(edits)
    malformed.pop("absolute")
    rejects("missing edit", "incomplete altered", checks.revised, specs, malformed)
    malformed = dict(edits, rounding=["94", "94"])
    rejects("null change", "ambiguous edit", checks.revised, specs, malformed)
    rejects("missing header", "independent specifications", checks.check_program,
            imports, claims[:-1], constraint)
    source, expected = program
    good = "\n".join(expected) + "\n"
    checks.exact_output(good, expected, "valid diagnostic")
    for reason, output in [
            ("off by one", good.replace(":0: error:", ":1: error:", 1)),
            ("timeout", good + "error: (deterministic) timeout at 'isDefEq'\n"),
            ("omitted rejection", "\n".join(expected[:-1])),
            ("reordered", "\n".join(expected[::-1])),
            ("wrong theorem", good.replace("Thin.open_bound ", "Thin.closed_bound ", 1))]:
        require(output != good, f"ineffective negative mutation {reason}")
        rejects(reason, "first discrepancy", checks.exact_output, output, expected, "changed")
    require(text_digest(source) == constraint, "unexpected source edits")


def board_layout(out, tests):
    # The original byte-for-byte comparison scripts expect tests/ and
    # formal/ to be siblings. A new private witness directory recreates
    # just that layout. No generated Lean file is used as a proof input.
    work = out / "witness"
    work.mkdir()
    sources = [case["script"] for case in tests.values() if case["script"].startswith("tests/")]
    paths = [(FORMAL / s, work / s) for s in sources]
    names = ["Bonus" + str(r) for r in (3, 4, 5, 6, 8, 10)]
    names.extend("Junction" + str(n) for n in (13, 16, 17, 19, 20, 21))
    paths.extend((FORMAL / (n + ".lean"), work / "formal" / (n + ".lean")) for n in names)
    for src, dst in paths:
        dst.parent.mkdir(exist_ok=True)
        with dst.open("xb") as stream:
            stream.write(src.read_bytes())
        require(digest(src) == digest(dst), f"witness copy {src.name}")
    return work, paths


def regenerated(name, text):
    if name == "six":
        rows = [[f"Bonus{r}", str(r), str(3*r+3), str(2*(r+1)*(3*r+3)),
                 digest(FORMAL / f"Bonus{r}.lean")] for r in (3, 4, 5, 6, 8, 10)]
    elif name == "tiny":
        rows = []
        for r,n in ((3,13), (4,16), (4,17), (5,19), (5,20), (5,21)):
            m = (r + 1)*n
            rows.append([*map(str, (r, n, 2*((m+1)//2), 2*(m//2), 2*m-2)),
                         digest(FORMAL / f"Junction{n}.lean")])
    else:
        return
    require([s.split() for s in text.splitlines()] == rows, f"wrong witness identity {name}")


def original_tests(env, out, tests):
    work, copies = board_layout(out, tests)
    for name, case in tests.items():
        root = work if case["script"].startswith("tests/") else FORMAL
        path = root / case["script"]
        require(path.stem == name, f"unexpected script {path}")
        log = out / example_log(name)
        args = [FORMAL / a for a in case["args"]]
        result = run([sys.executable, "-I", "-B", "-X", "utf8", path, *args], out, env, log)
        for sample in case["evidence"]:
            require(sample in result, f"missing {name} check {sample}")
        regenerated(name, result)
        if name == "odd":
            require(result.count("omission and false move rejected") == 2, "omitted abnormal example")
        if case.get("regenerate"):
            for file, expected in case["regenerate"].items():
                generated = result if file == "stdout" else (out / file).read_text(encoding="utf-8")
                require(generated == (FORMAL / expected).read_text(encoding="utf-8"),
                        f"regeneration changed {expected}")
        if case.get("sha256"):
            require(text_digest(result) == case["sha256"], f"changed check {name}")
        print("PASS board control", name, text_digest(result), flush=True)
    require(all(digest(src) == digest(dst) for src, dst in copies), "witness files changed")
    print(f"PASS {len(tests)} board checks and 14 regenerated Lean sources", flush=True)


def reader_controls(doc, claims, raw, graph, spec):
    pins, counts = doc["proof"], doc["declarations"]
    # Actual negative controls concern the unmodified theorem, the public
    # statement and the observed kernel paths, not just a mock transcript.
    n = 2 * len(claims)
    lines = raw.splitlines()
    bad = list(lines)
    bad[0] = bad[0].split("axioms: ")[0] + "axioms: sorryAx"
    bad[-1-n] = bad[0]
    rejects("bad axiom used twice", "sorryAx", checks.check_referee,
            "\n".join(bad), pins, claims, counts)
    bad = list(lines)
    bad[-2] += "!"
    rejects("broken linked type", "raw and linked", checks.check_referee,
            "\n".join(bad), pins, claims, counts)
    bad = dict(counts, Arc=counts["Arc"] + 1)
    rejects("wrong module count", "first discrepancy", checks.check_referee, raw, pins, claims, bad)
    names = [c["theorem"] for c in claims]
    bad = deepcopy(spec)
    bad["direct"].append(["Compare.wide", "Wrap.close_test"])
    rejects("missing comparison", "missing direct edge", routes.check, graph, names, bad)
    bad = deepcopy(spec)
    bad["avoid"]["Compare.wide"].append("Thin.complete_seeds")
    rejects("disallowed shortcut", "unexpected dependency", routes.check, graph, names, bad)
    if "Zebra.IsPath" in spec["read"]:
        # A universe annotation must not turn a genuine name into a miss, but
        # a longer name with the same prefix is a different declaration.
        bad_display = graph.replace("def Zebra.IsPath.", "def Zebra.IsPathExtra.", 1)
        require(bad_display != graph, "missing polymorphic predecessor")
        rejects("wrong polymorphic name", "definition readback Zebra.IsPath", routes.check,
                bad_display, names, spec)
    rejects("truncated graph", "wrong union", routes.check, graph.rsplit("UNION ", 1)[0] +
            "UNION 0\n", names, spec)
    print("PASS reader regressions on axioms, sheet, counts and kernel routes", flush=True)
