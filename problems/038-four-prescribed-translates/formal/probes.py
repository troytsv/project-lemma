"""Generate the exact declaration tests, including level-aware and altered inputs."""
from hashlib import sha256
import json
import re
from pathlib import Path

import checks
import boards
import formal_gate
import referee_statements as sheets
from lean_tools import FORMAL, PROBLEM, require

HERE = FORMAL / "checks"
GROUPS = {"triple": (9, 4, 23), "grid": (5, 2, 26), "fibres": (23, 21, 23),
          "equality": (13, 10, 41), "charges": (10, 8, 41), "plane": (4, 3, 32),
          "deletion": (21, 14, 47), "joint": (12, 9, 47), "recognition": (14, 10, 59)}
AUX = {"fibres": ["changed"], "deletion": ["changed", "finite", "weak", "variant"]}
SINGLE = ("SingleFourFibresEight", "SingleFourFibresFree")
GRAPH = {"Closure": checks.closure, "Audit": checks.component}


def prepared(name):
    return (HERE / (name + ".lean.in")).read_bytes()


def alter(imports, tests, limit=64):
    src = "".join(f"import {m}\n" for m in imports) + f"\nset_option maxErrors {limit}\n"
    positions = []
    for i, (tag, target, altered) in enumerate(tests):
        src += f"\n-- {tag}\ndef Alter{i} : Prop := (\n  {altered})\nexample : Alter{i} :=\n"
        positions.append((src.count("\n") + 1, target, tag))
        src += "  @" + target + "\n"
    return src.encode("utf-8"), positions


def edit_program(group, imports, claims, edits, levels):
    table = {r["id"]: r.copy() for r in claims}
    if group == "grid":
        table["grid"]["theorem"] = "AbelianFour.grid"
    if group == "plane":
        table["raw"]["theorem"] = "AbelianFour.Stability.Checks.actual"
        direct = levels.decode().split("def ExpectedDirect : Prop := (\n  ", 1)[1].split(")\ndef ExpectedRaw", 1)[0]
        table["direct"] = {"theorem": "AbelianFour.Stability.rectangle_gap", "type": direct.replace("Type u", "Type")}
    require({e[0] for e in edits} == set(table), f"missing altered statement for {group}")
    require(len({e[1] for e in edits}) == len(edits) == GROUPS[group][2], group)
    tests = []
    for claim_id, tag, before, after, *n in edits:
        item = table[claim_id]
        orig = item["type"]
        require(n in ([], [orig.count(before)]) and orig.count(before) == (n or [1])[0] > 0
                and before and before != after, (group, claim_id, tag))
        tests.append((tag, item["theorem"], orig.replace(before, after)))
    return alter(imports, tests, 76 if group == "recognition" else 64)


def auxiliary(imports, claims, negative):
    # The stock checker constructs level-free constants. Reuse the theorem's
    # own level parameters for the propositions with a Type* binder.
    src = formal_gate.lean_source(imports, claims)
    for i, row in enumerate(claims):
        if "Type*" not in row["type"]:
            continue
        expected = "LemmaPublicationGateExpected" + str(i)
        tick = chr(96) * 2 + expected
        old = "  unless ← Lean.Meta.withTransparency .all (Lean.Meta.isDefEq info.type (Lean.mkConst " + tick + ")) do"
        new = ('  let .defnInfo ref ← Lean.getConstInfo ' + tick + ' | throwError "reference kind"\n'
               '  unless info.levelParams.length == ref.levelParams.length do throwError "level parameters differ"\n'
               + old.replace(")) do", " (info.levelParams.map Lean.Level.param))) do"))
        require(src.count(old) == 1, expected)
        src = src.replace(old, new)
    lines = []
    rejects = []
    for line in src.splitlines():
        if negative and line.startswith(("example ", "#print ")):
            continue
        if negative and line.startswith("run_cmd "):
            target = claims[len(rejects)]["theorem"]
            rejects.append(f"Changed.lean:{len(lines)+1}:0: error: {target} does not have the independently specified proposition")
        lines.append(line)
    require(len(rejects) == (len(claims) if negative else 0), "auxiliary rejection coverage")
    return ("\n".join(lines) + "\n").encode("utf-8"), rejects


def folded(sheet, claims):
    src = sheet + "\n"
    for claim in claims:
        key = sheets.claim_name(claim)
        src += f'example : RefereeStatement.{key} = (\n  {claim["type"]}) := rfl\n'
    return src.encode("utf-8")


def plans(imports, claims, book):
    require(list(book) == list(GROUPS), "probe groups or ordering")
    targets, sources, failures = [], {}, {}
    all_imports = []
    for group, (n, levels, edits) in GROUPS.items():
        meta = book[group]
        mods = meta["imports"]
        for m in mods:
            if m not in all_imports:
                all_imports.append(m)
        groupdir = HERE / group
        for probe in meta["programs"]:
            if probe not in {"Alterations", "Gate", "Changed"}:
                key = group + "/" + probe
                sources[key] = prepared(key)
        if group in AUX:
            actual, rows = formal_gate.read_contracts(groupdir / "spec.json")
            require(mods == actual and sum("Type*" in c["type"] for c in rows) == levels, group)
            by_id = {r["id"]: r for r in rows}
            bad = []
            for variant in AUX[group]:
                trial_imports, trial = formal_gate.read_contracts(groupdir / (variant + ".json"))
                require(trial_imports == mods, variant)
                for changed in trial:
                    good = by_id[changed["id"]]
                    require(good["theorem"] == changed["theorem"] and good["type"] != changed["type"],
                            (group, variant, changed["id"]))
                if variant == "changed":
                    require({x["id"] for x in trial} == by_id.keys(), group)
                bad.extend(trial)
            require(len(bad) == edits, group)
            key = group + "/Changed"
            sources[group + "/Gate"] = auxiliary(mods, rows, False)[0]
            sources[key], failures[key] = auxiliary(mods, bad, True)
        else:
            prefix = group + "-"
            rows = [dict(c, id=c["id"][len(prefix):]) for c in claims if c["id"].startswith(prefix)]
            src = sources[group + "/EveryLevel"]
            require(src.count(b"if \xe2\x86\x90 Lean.Meta") == src.count(b"let .thmInfo") == levels, group)
            require(src.count(b"[Finite G]") == (1 if group in ("grid", "plane") else levels), group)
            changes = json.loads((groupdir / "edits.json").read_bytes())
            key = group + "/Alterations"
            sources[key], failures[key] = edit_program(group, mods, rows, changes, src)
        require(len(rows) == n and len(failures[key]) == edits, group)
        targets.extend(c["theorem"] for c in rows)
        for probe, info in meta["programs"].items():
            key = group + "/" + probe
            require(sha256(sources[key]).hexdigest() == info["source"], ("changed test source", key))
            if "reports" in info and probe not in SINGLE:
                seen = re.findall(r"(?m)^#print axioms (\S+)", sources[key].decode())
                require(len(seen) == len(set(seen)) and set(seen) == info["reports"].keys(), key)
    require(len(set(targets)) == len(targets) == 111 and all_imports == imports, "target inventory")
    require(sum(len(v) for v in failures.values()) == 339, "changed input inventory")
    known = {r["id"]: r for r in claims}
    a, b = known["equality-five-shifts"], known["joint-five-shifts"]
    require(a["theorem"] != b["theorem"] and a["type"] != b["type"], "five-shift distinction")
    key = "combined/Alterations"
    sources[key], failures[key] = alter(imports, [(x["id"], x["theorem"], y["type"]) for x, y in ((a,b), (b,a))])
    sources["combined/Folded"] = folded((PROBLEM / "Statement.lean").read_text(encoding="utf-8"), claims)
    sources["combined/Supplement"] = supplement(sources)
    code, extra = boards.contrasts(sources["recognition/Evaluate"].decode().split("#eval", 1)[0])
    sources["combined/Contrasts"] = code
    return targets, sources, failures, extra


def evaluate(label, output, info, failures):
    probe = Path(label).name
    if probe in GRAPH:
        data = GRAPH[probe](output)
        require(data[2] == info["graph"], ("changed imports, declarations, edges or totals", label))
        return data
    if probe == "Alterations":
        checks.check_changes(output, failures[label])
    elif probe == "Changed":
        require(output.splitlines() == failures[label], label)
    elif probe == "Contrasts":
        rows = [json.loads(line) for line in output.splitlines()]
        require(checks.canonical(rows) == checks.canonical(info["values"]), label)
    elif probe == "Evaluate":
        rows = [json.loads(line) for line in output.splitlines()]
        require(checks.canonical(rows) == checks.canonical(list(info["values"].values())) and
                len(rows) == 12 and sum(len(r) == 9 and r[4:] == [1,1,1,1,0] for r in rows) == 9, label)
    elif probe in {"Folded", "Supplement"}:
        require(output == "", "folded statement check")
    else:
        if probe in SINGLE:
            lines = output.splitlines()
            require(len(lines) >= 2 and "theorem AbelianFour.square.eq_1." in lines[0] and
                    checks.fingerprint(lines[:-1]) == info["body"], label)
            output = lines[-1]
        require(checks.reports(output) == info["reports"], label)
    return None

def supplement(sources):
    # In two older probes a single finite-only type was reused against several
    # statements. Keep those scripts byte-for-byte and test matched restrictions too.
    grid = sources["grid/EveryLevel"].decode()
    rect = sources["plane/EveryLevel"].decode()
    types = [
        grid[grid.index("def PlaneFields"):grid.index("\nrun_cmd")].strip(),
        rect[rect.index("def ExpectedDirect"):rect.index("def ExpectedRaw")].strip(),
        rect[rect.index("def ExpectedRaw"):rect.index("def ExpectedBridge")].strip()]
    require(all(t.count("[AddCommGroup G]") == 1 for t in types), "restriction targets")
    st = "import Lean\nimport GridCases\nimport PlaneCases\n\nuniverse u\n"
    st += "\n".join(t.replace("[AddCommGroup G]", "[AddCommGroup G] [Finite G]") for t in types)
    st += "\ndef ExpectedBridge : Prop := ExpectedDirect.{u} ↔ ExpectedRaw.{u}\n"
    for actual, wrong in [
            ("AbelianFour.GridChecks.fields", "PlaneFields"),
            ("AbelianFour.Stability.Checks.actual", "ExpectedRaw"),
            ("AbelianFour.Stability.Checks.raw_iff", "ExpectedBridge")]:
        st += ("run_cmd Lean.Elab.Command.liftTermElabM do\n"
               "  let .thmInfo t ← Lean.getConstInfo " + chr(96)*2 + actual + ' | throwError "not theorem"\n'
               '  let [v] := t.levelParams | throwError "expected arbitrary level"\n'
               '  let bad := Lean.mkConst ' + chr(96)*2 + wrong + ' [.param v]\n'
               '  if ← Lean.Meta.withTransparency .all (Lean.Meta.isDefEq t.type bad) then\n'
               '    throwError "finite-only replacement accepted"\n')
    return st.encode("utf-8")
