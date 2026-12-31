"""Serial source replay, kernel dependency check and referee audit for Problem 044."""
import argparse
from contextlib import chdir, redirect_stderr, redirect_stdout
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import traceback
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parent
TOOLS = HERE.parents[2] / "tools/skills/project-lemma-publication/scripts"
if not (TOOLS / "referee_replay.py").is_file():
    raise SystemExit("Extract the entire archive including its tools directory.")
sys.path.insert(0, str(TOOLS))
import formal_gate
import referee
import referee_statements

CONTRACTS = HERE / "theorem-contracts.json"
ROOTS = ["WatsonResults"]
GRAPH = {
    "WatsonRect": ["Init"],
    "WatsonStars": ["Init"],
    "WatsonClient": ["WatsonRect"],
    "WatsonTensor": ["WatsonRect"],
    "WatsonOdd": ["WatsonStars"],
    "WatsonTagged": ["Init"],
    "WatsonBoxes": ["WatsonRect", "WatsonTagged"],
    "WatsonFifth": ["WatsonRect"],
    "WatsonFull": ["WatsonBoxes"],
    "WatsonAllowed": ["WatsonFull"],
    "WatsonResults": ["WatsonClient", "WatsonTensor", "WatsonOdd", "WatsonAllowed", "WatsonFifth"],
}
REQUIRED = {
    "entries": "WatsonRect.binary",
    "masks": "WatsonClient.all_entries",
    "conversion": "WatsonRect.Partition.factors",
    "partition-four": "WatsonRect.fourth",
    "product-four": "WatsonRect.fourth_factors",
    "partition-bound": "WatsonRect.from_four",
    "product-bound": "WatsonRect.factors_from_four",
    "masks-four": "WatsonClient.fourth",
    "masks-bound": "WatsonClient.higher",
    "orientation": "WatsonClient.reversal",
    "boundary": "WatsonClient.boundary",
    "star-safety": "WatsonStars.safe",
    "star-bound": "WatsonStars.bound",
    "star-attainment": "WatsonStars.attained",
    "odd-eight": "WatsonOdd.eight",
    "tensor": "WatsonTensor.product",
    "groups": "WatsonTensor.grouped",
    "group-products": "WatsonTensor.grouped_factors",
    "backward": "WatsonResults.fromFactors",
    "equivalence": "WatsonResults.equivalence",
    "tag-bound": "WatsonTagged.bound",
    "tag-extremes": "WatsonTagged.extremeSigns",
    "tag-sharp": "WatsonTagged.sharp",
    "edge-endpoints": "WatsonBoxes.endpoints",
    "common-box": "WatsonBoxes.shared",
    "box-walk": "WatsonBoxes.walk",
    "box-signs": "WatsonBoxes.signs",
    "box-bound": "WatsonBoxes.bound",
    "odd-rule": "WatsonBoxes.onBox",
    "odd-safety": "WatsonBoxes.safe",
    "odd-switching": "WatsonBoxes.alternating",
    "odd-status": "WatsonBoxes.permanentExtreme",
    "odd-sharp": "WatsonBoxes.sharp",
    "attached-four": "WatsonFifth.fixed_fourth",
    "attached-four-factors": "WatsonFifth.fixed_fourth_factors",
    "suffix-five": "WatsonFifth.fifth",
    "suffix-five-factors": "WatsonFifth.fifth_factors",
    "layer-counts": "WatsonResults.counts",
    "conditional-first": "WatsonResults.first_failure",
    "full-partition": "WatsonFull.Restricted.partition",
    "full-single": "WatsonFull.single_iff",
    "full-lower": "WatsonFull.lower",
    "full-attain": "WatsonFull.attain",
    "full-minimum": "WatsonFull.minimum",
    "full-four": "WatsonFull.four",
    "full-five": "WatsonFull.five",
    "allowed-labels": "WatsonAllowed.equivalence",
    "allowed-price": "WatsonAllowed.minimum_price",
    "allowed-four": "WatsonAllowed.four",
    "allowed-five": "WatsonAllowed.five",
}
CLIENTS = ("Targets", "ExtraTargets", "StarClient", "StarTargets",
           "TaggedClient", "TaggedTargets", "BoxClient", "BoxTargets", "FifthClient",
           "FullClient", "FullTargets", "ResultTargets")
READERS = ("Inventory", "VerifiedReader", "TaggedReader", "BoxReader", "FullReader2")
REJECTIONS = {
    "Reject": [(17, 34), (18, 61), (19, 48), (20, 39), (21, 41), (25, 2), (29, 2), (33, 2)],
    "StarMutations": [(10, 2), (13, 2), (16, 2), (20, 2), (28, 2), (36, 2), (44, 2), (47, 2)],
    "TaggedMutations": [(12, 2), (15, 2), (20, 21), (24, 2), (31, 2), (35, 2), (40, 2)],
    "BoxMutations": [(12, 2), (16, 29), (20, 23), (24, 2), (28, 2), (33, 2)],
    "FifthReject": [(19, 39), (20, 40), (21, 41), (22, 38), (23, 43), (24, 39), (25, 41), (26, 38)],
    "ResultReject": [(8, 2), (11, 2), (16, 2), (19, 2)],
    "FullMutations": [(13, 2), (15, 2), (17, 2), (20, 2), (25, 2), (27, 2),
                      (29, 2), (32, 2), (45, 2), (47, 2), (66, 2), (69, 2)],
    "AllowedReject": [(9, 2), (13, 2), (20, 2), (25, 2)],
}
APPLICATIONS = {("TaggedMutations", 20), ("BoxMutations", 16), ("BoxMutations", 20)}
DIRECT = sum(map(len, REJECTIONS.values()))
TEMPLATES = {"Kernel", "Operation", *CLIENTS, *READERS, *REJECTIONS}
SCRIPTS = ("formal_gate.py", "referee.py", "referee_statements.py", "referee_replay.py")
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
FLAGS = ["-j1", "-M3700",
         "-DElab.async=false", "-DwarningAsError=true"]
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|native_decide|native|unsafe|partial|opaque|run_cmd|run_tac|"
    r"extern|implemented_by|skipKernelTC|elab|macro|meta)\b"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def unique(pairs):
    data = dict(pairs)
    require(len(pairs) == len(data), "duplicate inventory key")
    return data


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def fixed_file(path, expected):
    require(path.is_file() and not path.is_symlink() and path.resolve() == path
            and digest(path) == expected, f"changed or redirected input: {path}")


def altered(claims, edits):
    require(edits.keys() == {c["id"] for c in claims}, "alteration inventory differs")
    result = []
    for c in claims:
        pair = edits[c["id"]]
        require(isinstance(pair, list) and len(pair) == 2 and all(isinstance(s, str) for s in pair),
                f"bad alteration for {c['id']}")
        before, after = pair
        require(before and before != after and c["type"].count(before) == 1,
                f"ambiguous alteration for {c['id']}")
        result.append(dict(c, type=c["type"].replace(before, after)))
    return result


def check_inputs():
    pins = read_json(HERE / "sources.json")
    require(set(pins) == {"order", "proof", "imports", "checks", "test_imports"}
            and pins["order"] == list(GRAPH) and pins["imports"] == GRAPH,
            "unexpected source order or imports")
    checks = {"formal/audit/" + m + ".lean.in" for m in TEMPLATES}
    checks.update(("formal/theorem-contracts.json", "formal/alterations.json",
                   "formal/lean-toolchain", "formal/replay.py", "Statement.lean", "verification/physical.py"))
    require(checks == pins["checks"].keys(), "missing or extra pinned checks")
    require({p.name for p in (HERE / "audit").iterdir()} == {m+".lean.in" for m in TEMPLATES},
            "unexpected audit template directory")
    for name in checks:
        fixed_file(PROBLEM / name, pins["checks"][name])
    require((HERE / "lean-toolchain").read_bytes() == b"leanprover/lean4:v4.36.0\n",
            "unexpected toolchain pin")
    sources = referee.module_sources(PROBLEM)
    require(GRAPH.keys() == pins["proof"].keys() == sources.keys(), "source inventory differs")
    require(set(HERE.rglob("*.lean")) == set(sources.values()), "unlisted Lean source")
    seen = {"Init"}
    for name, parents in GRAPH.items():
        path = sources[name]
        require(path == HERE / (name + ".lean"), f"wrong module path for {name}")
        fixed_file(path, pins["proof"][name])
        text = path.read_text(encoding="utf-8")
        require(not FORBIDDEN.search(text) and not referee.source_has_sorry(text),
                f"review proof source {name}")
        require(re.findall(r"^import (.+)$", text, flags=re.M) == parents
                and set(parents) <= seen, f"wrong imports for {name}")
        seen.add(name)
    require(pins["test_imports"].keys() == TEMPLATES, "audit import inventory")
    planned = [*GRAPH, *CLIENTS, *READERS, *REJECTIONS, "Kernel", "Operation", "Statement", "ChangedTypes"]
    require(len(planned) == len({n.casefold() for n in planned}), "overlapping module names")
    for name in (*CLIENTS, *READERS, *REJECTIONS, "Kernel", "Operation"):
        source = (HERE / "audit" / (name + ".lean.in")).read_text(encoding="utf-8")
        parents = re.findall(r"^import (.+)$", source, flags=re.M)
        require(parents and parents == pins["test_imports"][name] and
                all(p in seen or (name not in CLIENTS and p.startswith("Lean.")) for p in parents),
                f"wrong audit import for {name}")
        if name in CLIENTS:
            require(not FORBIDDEN.search(source) and not referee.source_has_sorry(source),
                    f"review client source {name}")
            seen.add(name)
    inventory = read_json(CONTRACTS)
    _, imports, claims = referee_statements.check_statement(PROBLEM)
    require(imports == ROOTS and claims == inventory["claims"] and len(claims) == len(REQUIRED)
            and {c["id"]: c["theorem"] for c in claims} == REQUIRED, "incomplete theorem inventory")
    changes = altered(claims, read_json(HERE / "alterations.json"))
    comparisons()
    product_tests(claims, changes)
    return pins, claims, changes, {p: digest(TOOLS / p) for p in SCRIPTS}


def run(cmd, out, env, log, expected=0):
    job = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / log).write_bytes(job.stdout)
    text = job.stdout.decode("utf-8").replace("\r\n", "\n")
    require(job.returncode == expected, f"{log}: exit code {job.returncode}\n{text}")
    return text


def build(cmd, out, env, pins, order):
    objects = {}
    for i, name in enumerate(order, 1):
        src = out / f"{name}.lean"
        obj = out / f"{name}.olean"
        shutil.copyfile(HERE / src.name, src)
        require(digest(src) == pins[name], f"changed input {name}")
        require(not obj.exists(), f"existing object {name}")
        text = run([*cmd, "-o", obj.name, src.name], out, env, f"{name}.log")
        require(not text and obj.is_file(), f"{name}: unexpected build result\n{text}")
        objects[name] = digest(obj)
        print(f"Built {i}/{len(order)} {name}", flush=True)
    return objects


def kernel_check(cmd, out, env, pins, claims):
    code = (HERE / "audit/Kernel.lean.in").read_text(encoding="utf-8")
    code = code.replace("$IMPORTS", ", ".join("{module := `" + n + "}" for n in ROOTS))
    code = code.replace("$MODULES", " ".join(sorted(pins)))
    code = code.replace("$ROOTS", " ".join(c["theorem"] for c in claims))
    (out / "Kernel.lean").write_bytes(code.encode())
    text = run([*cmd, "Kernel.lean"], out, env, "kernel.log")
    lines = text.splitlines()
    matches = [re.fullmatch(r"used (\w+) (\d+) of (\d+)", line) for line in lines[:-1]]
    require(len(lines) == len(pins) + 1 and all(matches), f"missing dependency data\n{text}")
    require({m[1] for m in matches} == pins.keys(), "kernel import coverage mismatch")
    require(all(0 < int(m[2]) <= int(m[3]) for m in matches), "unexpected module count")
    summary = re.fullmatch(rf"replayed {len(claims)} roots, {len(pins)} modules, "
                           r"(\d+) constants, (\d+) theorems", lines[-1])
    require(summary and int(summary[1]) >= int(summary[2]) >= len(claims),
            f"kernel replay did not complete\n{text}")
    print(lines[-1], flush=True)
    return {m[1]: int(m[3]) for m in matches}


def product_tests(claims, changes):
    # Keep the exact additive alteration. Compare the operations before
    # specializing the label count, then refute the closed altered statement.
    index = [c["id"] for c in claims].index("product-four")
    claim, edit = claims[index], changes[index]
    good, bad = claim["type"], edit["type"]
    require(edit["id"] == claim["id"] and edit["theorem"] == claim["theorem"]
            and good.count("609") == 3 and good.count(").toNat * (B") == 1
            and bad == good.replace(").toNat * (B", ").toNat + (B"),
            "unexpected product-four control")
    code = (HERE / "audit/Operation.lean.in").read_text(encoding="utf-8")
    for key, body in (("$MULTIPLIED", good.replace("609", "m")),
                      ("$ADDED", bad.replace("609", "m")), ("$LITERAL", bad)):
        require(code.count(key) == 1, f"operation marker {key}")
        code = code.replace(key, "  " + body.replace("\n", "\n  "))
    # Also test the theorem at a different dimension in the 50-way check.
    dimensions = list(changes)
    dimensions[index] = dict(claim, type=good.replace("609", "608"))
    return code, dimensions


def operation_check(cmd, out, env, code):
    (out / "Operation.lean").write_bytes(code.encode("utf-8"))
    text = run([*cmd, "Operation.lean"], out, env, "operation.log")
    names = ["WatsonOperation.noAddition", "WatsonOperation.incompatible"]
    require(len(text.splitlines()) == 2 and list(referee.parse_axiom_reports(text)) == names,
            f"operation proof reports differ\n{text}")
    print("Refuted the original additive alteration for every label count, including 609.", flush=True)


def altered_types(cmd, out, env, changes):
    # Keep only the definitional comparisons. Syntax errors and timeouts must fail here.
    code = formal_gate.lean_source(ROOTS, changes)
    lines = [line for line in code.splitlines() if not line.startswith(("example ", "#print "))]
    (out / "ChangedTypes.lean").write_bytes(("\n".join(lines) + "\n").encode())
    marks = [i for i, line in enumerate(lines, 1) if line.startswith("run_cmd ")]
    expected = [
        f"ChangedTypes.lean:{i}:0: error: {c['theorem']} does not have the independently specified proposition"
        for i, c in zip(marks, changes, strict=True)
    ]
    text = run([*cmd, "ChangedTypes.lean"], out, env, "alterations.log", expected=1)
    require(text.splitlines() == expected, f"unexpected altered-type results\n{text}")
    print(f"Rejected {len(changes)} altered propositions at the intended comparisons.", flush=True)


def referee_log(cmd, out, env):
    """Run the repository CLI in this serial driver, with Lean still isolated."""
    script = TOOLS / "referee_replay.py"
    log = out / "referee.log"
    argv, environ, tempdir = sys.argv, dict(os.environ), tempfile.tempdir
    saved = {m.__name__: m for m in (formal_gate, referee, referee_statements)}
    status = 0

    def set_env(values):
        for key in set(os.environ) - set(values):
            del os.environ[key]
        for key, value in values.items():
            if os.environ.get(key) != value:
                os.environ[key] = value

    # Both streams share one file, including argparse diagnostics on failure.
    with (log.open("x", encoding="utf-8", buffering=1) as stream, chdir(out),
          redirect_stdout(stream), redirect_stderr(stream)):
        try:
            sys.argv = [str(script), str(CONTRACTS), "--", *map(str, cmd)]
            set_env(env)
            tempfile.tempdir = env["TMPDIR"]
            # Import the referee tools afresh from the same scripts directory.
            for name in saved:
                del sys.modules[name]
            runpy.run_path(str(script), run_name="__main__")
        except SystemExit as exc:
            status = 0 if exc.code is None else exc.code
            if not isinstance(status, int):
                print(status, file=sys.stderr)
                status = 1
        except Exception:
            traceback.print_exc()
            status = 1
        finally:
            sys.modules.update(saved)
            sys.argv, tempfile.tempdir = argv, tempdir
            set_env(environ)
    text = log.read_bytes().decode("utf-8").replace("\r\n", "\n")
    require(status == 0, f"{log.name}: exit code {status}\n{text}")
    return text


def audit(cmd, out, env, pins, claims, changes):
    counts = kernel_check(cmd, out, env, pins, claims)
    statement = run([*cmd, PROBLEM / "Statement.lean"], out, env, "statement.log")
    require(not statement, f"unexpected statement diagnostics\n{statement}")
    gate = referee_log(cmd, out, env)
    print(gate, end="", flush=True)
    expect = [f"PASS module axiom audit | {len(pins)} modules | {sum(counts.values())} kernel declarations",
              f"PASS statement contracts | {len(claims)} exact theorem types"]
    lines = gate.splitlines()
    require([s for s in lines if s.startswith("PASS ")] == expect, "incomplete referee audit")
    require(sorted(s for s in lines if s.startswith("REFEREE_MODULE ")) ==
            sorted(f"REFEREE_MODULE {m} {n}" for m, n in counts.items()), "module count mismatch")
    names = [f"{c['id']} | {target} | axioms: " for i, c in enumerate(claims)
             for target in (c["theorem"], f"LemmaPublicationGateExpected{i}")]
    reports = [s for s in lines if "| axioms: " in s]
    for line, name in zip(reports, names + names, strict=True):
        axioms = line.removeprefix(name)
        require(line.startswith(name) and (axioms == "none" or set(axioms.split(", ")) <= formal_gate.AXIOMS),
                f"bad axiom report: {line}")
    code, dimensions = product_tests(claims, changes)
    operation_check(cmd, out, env, code)
    altered_types(cmd, out, env, dimensions)
    return counts


# Keep the source and independent name for every comparison. A header test is
# separate from the literal clients using column masks or filtered lists.
SIMPLE = {
    "WatsonRect.binary": "RectAudit.binary",
    "WatsonRect.Partition.factors": "RectAudit.convert",
    "WatsonRect.fourth": "RectAudit.fourP",
    "WatsonRect.fourth_factors": "RectAudit.fourF",
    "WatsonRect.from_four": "RectAudit.forP",
    "WatsonRect.factors_from_four": "RectAudit.forF",
    "WatsonClient.all_entries": "RectAudit.masks",
    "WatsonClient.fourth": "RectAudit.checkFour",
    "WatsonClient.higher": "RectAudit.checkAll",
    "WatsonClient.boundary": "RectAudit.bounds",
    "WatsonClient.reversal": "RectAudit.sample",
    "WatsonTensor.product": "MoreAudit.product",
    "WatsonTensor.grouped": "MoreAudit.groups",
    "WatsonTensor.grouped_factors": "MoreAudit.products",
    "WatsonOdd.eight": "MoreAudit.excluded",
    "WatsonFifth.fifth": "FifthClient.p5",
    "WatsonFifth.fifth_factors": "FifthClient.f5",
    "WatsonFifth.fixed_fourth": "FifthClient.p4",
    "WatsonFifth.fixed_fourth_factors": "FifthClient.f4",
    "WatsonResults.fromFactors": "ResultTargets.readProduct",
    "WatsonResults.equivalence": "ResultTargets.conversion",
    "WatsonResults.counts": "ResultTargets.numbers",
    "WatsonResults.first_failure": "ResultTargets.prior",
    "WatsonAllowed.equivalence": "ResultTargets.recode",
    "WatsonAllowed.minimum_price": "ResultTargets.cost",
    "WatsonAllowed.four": "ResultTargets.four",
    "WatsonAllowed.five": "ResultTargets.five",
}


def full_comparisons():
    # FullReader2 first inventories these six modules separately. Its exact
    # client expression has its own binder and local proof of a nonzero numeral.
    result = []
    definitions = ("Key", "plain", "eraseAt", "Erased", "Single", "Legal",
                   "Left", "Rectangles", "Restricted", "budget")
    client = ("kind", "base", "replace", "erased", "single", "legal",
              "rows", "labels", "allowed", "number")
    for source, target in zip(definitions, client, strict=True):
        a, b = "WatsonFull."+source, "FullTargets."+target
        result.extend([("type", a, b, True), ("value", a, b, source not in {"eraseAt", "Legal", "Left"})])
        if source == "eraseAt":
            result.extend([(mode, a+"._proof_1", b+"._proof_1", True) for mode in ("auxType", "auxBody")])
            result.append(("aligned", a, b, True))
        if source in ("Legal", "Left"):
            for mode in ("matchType", "matchBody", "binderType", "binderBody"):
                result.append((mode, a+".match_1", b+".match_1", mode.startswith("binder")))
            result.append(("matcherAligned", a, b, True))
    for a, b in zip(("Restricted.partition", "single_iff", "lower", "attain", "minimum", "four", "five"),
                    ("project", "exactlyOne", "charge", "existsEq", "least", "fourth", "fifth"), strict=True):
        result.append(("header", "WatsonFull."+a, "FullTargets."+b, True))
    left, right = "FullClient.literal", "FullTargets.specification"
    result.extend([("literal", left, right, False), ("fullBinder", left, "hk|_hk", False),
                   ("literalAligned", left, right, True),
                   ("fullLinks", left, "WatsonRect.M|WatsonFull.minimum|FullClient.equivalent", True)])
    return result


def comparisons():
    result = {n: [] for n in READERS}
    for a, b in SIMPLE.items():
        result["Inventory"].append(("TYPE", a, b, a != "WatsonClient.reversal"))
    stars = result["VerifiedReader"]
    tags = result["TaggedReader"]
    boxes = result["BoxReader"]

    def aux(group, a, b):
        for mode in ("auxType", "auxBody"):
            group.append((mode, a, b, True))

    def body(group, a, b, raw=True):
        group.extend([("type", a, b, True), ("value", a, b, raw)])

    aux(stars, "WatsonStars.eraseAt._proof_1", "StarTargets.star._proof_1")
    for a, b in zip(("Word", "Inside", "Line", "Admits", "eraseAt", "Lit"),
                    ("letters", "box", "edge", "condition", "star", "onRow"), strict=True):
        left, right = "WatsonStars."+a, "StarTargets."+b
        raw = a not in ("eraseAt", "Lit")
        body(stars, left, right, raw)
        if not raw:
            stars.append(("inlined", left, right, True))
    for h in ("safe", "bound", "attained"):
        stars.extend([("header", "WatsonStars."+h, "StarTargets."+h, True),
                      ("expanded", "WatsonStars."+h, "StarClient."+h, False)])

    headers = ("bound", "extremeSigns", "sharp")
    for h in headers:
        tags.append(("LITERAL", "TaggedClient."+h, "WatsonTagged."+h, True))
    for h in headers:
        tags.append(("header", "WatsonTagged."+h, "TaggedTargets."+h, True))
    for a, b in zip(("Word", "tail", "sign", "Extreme", "distance", "oddThrees"),
                    ("letters", "drop", "sgn", "corners", "hamming", "odd"), strict=True):
        left, right = "WatsonTagged."+a, "TaggedTargets."+b
        raw = a not in ("Extreme", "oddThrees")
        body(tags, left, right, raw)
        if not raw:
            # One check for each body that needs the auxiliary, even when reused.
            aux(tags, "_private.WatsonTagged.0.WatsonTagged.words._proof_1",
                "TaggedTargets.corners._proof_1")
            tags.append(("renamed", left, right, True))
        if a in ("distance", "oddThrees"):
            tags.append(("BINDER", left, "_emptyLeft" if a == "distance" else "_emptyWord", False))

    for a, b in zip(("Inside", "Alternates", "Switch", "Permanent", "digit", "paint", "oddRule"),
                    ("member", "edge", "rule", "status", "encode", "encoded", "action"), strict=True):
        left, right = "WatsonBoxes."+a, "BoxTargets."+b
        body(boxes, left, right, a != "digit")
        if a == "digit":
            aux(boxes, left+"._proof_1", right+"._proof_1")
            boxes.append(("renamed", left, right, True))
    for h in ("endpoints", "shared", "walk", "signs", "bound", "onBox", "safe",
              "alternating", "permanentExtreme", "sharp"):
        boxes.append(("header", "WatsonBoxes."+h, "BoxTargets."+h, True))
    for a, b in (("relation", "signs"), ("upper", "bound"), ("attained", "sharp")):
        boxes.extend([("header", "BoxClient."+a, "BoxTargets."+a, True),
                      ("LITERAL", "BoxClient."+a, "WatsonBoxes."+b, False)])
    result["FullReader2"] = full_comparisons()
    roots = [a for events in result.values() for mode, a, _, _ in events
             if mode in ("TYPE", "header") and not a.startswith("BoxClient.")]
    require(sorted(roots) == sorted(REQUIRED.values()), "header and contract inventories differ")
    return result


def declarations(lines, owners):
    # The three extra slots are the type, constructor and recursor of a single
    # private chart. None is an axiom. The Lean code checks every slot and edge.
    chart = "_private.WatsonFifth.0.WatsonFifth.Chart"
    special = ({chart: "inductive", chart+".mk": "ctor", chart+".rec": "recursor"}
               if "WatsonFifth" in owners else {})
    modules, seen = {}, {}
    for owner in owners:
        count = 0
        while (line := next(lines, "")).startswith("DECL|"):
            _, mod, kind, name, axioms, links = line.split("|", 5)
            require(mod == owner and name and name not in seen, f"duplicate or misplaced {name}")
            if name in special:
                require(mod == "WatsonFifth" and kind == special.pop(name), f"chart slot {name}")
            else:
                require(kind in ("def", "thm"), f"unexpected declaration kind {name}")
            require(axioms.startswith("#[") and axioms.endswith("]") and
                    links.startswith("#[") and links.endswith("]"), f"incomplete audit {name}")
            seen[name] = (mod, kind)
            count += 1
        require(count > 0 and line == f"MODULE|{owner}|{count}", f"inventory {owner}: {line[:140]}")
        modules[owner] = count
    require(not special, "missing chart slots")
    return modules, seen


def read_comparisons(lines, events):
    def exact(expected):
        actual = next(lines, "")
        require(actual == expected, f"expected {expected}, found {actual[:160]}")

    def expression(prefix):
        actual = next(lines, "")
        require(actual.startswith(prefix+"Lean.Expr."), f"missing expression {prefix}")

    for mode, a, b, raw in events:
        if mode in ("fullBinder", "fullLinks"):
            kind = "BINDER" if mode == "fullBinder" else "LITERAL"
            exact(f"{kind}|{a}|{b}")
            continue
        if mode == "LITERAL":
            exact(f"LITERAL|{a}|from={b}")
            if raw:
                expression(f"CLIENT|{a}|")
            continue
        flag = str(raw).lower()
        if mode == "BINDER":
            exact(f"BINDER|{a}|{b}|raw=false|kernel=both|meta=both")
            continue
        if mode == "TYPE":
            exact(f"TYPE|{a}|{b}|raw={flag}|literal=true|kernel=both|meta=both")
            key = ""
        else:
            exact(f"MATCH|{mode}|{a}|{b}|raw={flag}|kernel=both|meta=both")
            key = mode+"|"
        expression(f"ACT|{key}{a}|")
        expression(f"EXP|{key}{b}|")
    require(next(lines, None) is None, "unexpected reader output")


def inspect_readers(reports, counts):
    require(list(reports) == list(READERS), "missing or reordered reader")
    expected = comparisons()
    for reader, lines in reports.items():
        it = iter(lines)
        if reader == "Inventory":
            modules, seen = declarations(it, (*GRAPH, *CLIENTS))
            require({m: modules[m] for m in GRAPH} == counts, "incomplete proof inventory")
            for name in REQUIRED.values():
                require(seen.get(name) == (name.split(".")[0], "thm"), f"wrong theorem owner {name}")
        elif reader == "FullReader2":
            local = ("WatsonRect", "WatsonTagged", "WatsonBoxes", "WatsonFull", "FullClient", "FullTargets")
            sizes, subset = declarations(it, local)
            require(sizes == {m: modules[m] for m in local} and sum(sizes.values()) == 299,
                    "full-star inventory counts changed")
            require(subset == {a: pair for a, pair in seen.items() if pair[0] in local},
                    "full-star declaration ownership changed")
        read_comparisons(it, expected[reader])
    return modules


def require_rejections(name, text):
    expected = []
    for row, col in REJECTIONS[name]:
        cause = ("Application type mismatch: The argument" if (name, row) in APPLICATIONS
                 else "Type mismatch")
        expected.append(f"{name}.lean:{row}:{col}: error: {cause}")
    found = [s for s in text.splitlines() if re.search(r"error|warning|timeout|panicked", s, re.I)]
    require(found == expected and text.count("but is expected to have type") == len(expected),
            f"wrong failure in {name}\n{text}")


def read_clients(cmd, out, env, counts, checks):
    clients = out / "clients"
    clients.mkdir()
    env = dict(env, LEAN_PATH=os.pathsep.join((str(clients), str(out / "build"))))
    reports, objects = {}, {}
    for name in (*CLIENTS, *READERS, *REJECTIONS):
        template = f"formal/audit/{name}.lean.in"
        src = clients / f"{name}.lean"
        shutil.copyfile(PROBLEM / template, src)
        fixed_file(src, checks[template])
        options = ["-o", name+".olean"] if name in CLIENTS else []
        text = run([*cmd, *options, src.name], clients, env, name+".log",
                   expected=1 if name in REJECTIONS else 0)
        if name in CLIENTS:
            require(not text and src.with_suffix(".olean").is_file(), f"client {name}\n{text}")
            objects[name] = digest(src.with_suffix(".olean"))
        elif name in READERS:
            reports[name] = text.splitlines()
        else:
            require_rejections(name, text)
        fixed_file(src, checks[template])
    for name, sha in objects.items():
        fixed_file(clients / (name+".olean"), sha)
    modules = inspect_readers(reports, counts)
    print(f"Checked {sum(modules.values())} declarations across proof and client modules.")
    print(f"Rejected {DIRECT} direct changes at the required assignments.")
    return modules, objects


def replay(lean, out, data):
    pins, claims, changes, scripts = data
    # Keep the referee's -B -E -s -X utf8 settings when sharing the interpreter.
    require(sys.flags.dont_write_bytecode and sys.flags.ignore_environment
            and sys.flags.no_user_site and sys.flags.utf8_mode,
            "Run the proof with python3 -I -B -X utf8 replay.py as documented.")
    binary = shutil.which(lean)
    require(binary, "Supply --lean or put Lean 4.36.0 on PATH.")
    binary = Path(binary).absolute()
    build_dir = out / "build"
    build_dir.mkdir()
    shutil.copyfile(HERE / "lean-toolchain", out / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(build_dir), LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    scratch = out / "scratch"
    scratch.mkdir()
    env.update(TMPDIR=str(scratch), TMP=str(scratch), TEMP=str(scratch))
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    version = run([binary, "--version"], out, env, "version.log").strip()
    require("version 4.36.0," in version and COMMIT in version, f"unexpected Lean: {version}")
    print(version, *FLAGS, flush=True)
    cmd = [binary, *FLAGS]
    objects = build(cmd, build_dir, env, pins["proof"], pins["order"])
    counts = audit(cmd, build_dir, env, pins["proof"], claims, changes)
    modules, clients = read_clients(cmd, out, env, counts, pins["checks"])
    require(check_inputs() == data, "inputs changed during replay")
    for name, before in objects.items():
        fixed_file(build_dir / (name+".olean"), before)
        fixed_file(build_dir / (name+".lean"), pins["proof"][name])
    receipt = dict(version=version, flags=FLAGS, scripts=scripts, driver=digest(Path(__file__)),
                   sources=digest(HERE / "sources.json"), proof=pins["proof"], objects=objects,
                   contracts=REQUIRED, rejected=len(changes), direct=DIRECT,
                   client_objects=clients,
                   declarations=counts, client_declarations={m: modules[m] for m in CLIENTS})
    (out / "receipt.json").write_bytes((json.dumps(receipt, indent=2) + "\n").encode())
    print(f"PASS Watson | {len(objects)} modules | {len(claims)} contracts | "
          f"{len(changes)} alterations | {DIRECT} direct rejections")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="create a new directory outside the paper")
    mode.add_argument("--check", "--sources", action="store_true", help="check inputs without Lean")
    args = parser.parse_args()
    data = check_inputs()
    print(f"Checked {len(GRAPH)} sources and {len(REQUIRED)} contract entries.", flush=True)
    if args.check:
        return
    if args.output:
        out = args.output.resolve()
        require(not out.is_relative_to(PROBLEM), "use a fresh directory outside the paper")
        out.mkdir(parents=True, exist_ok=False)
        replay(args.lean, out, data)
    else:
        with TemporaryDirectory(prefix="watson044-") as directory:
            replay(args.lean, Path(directory).resolve(), data)


if __name__ == "__main__":
    main()
