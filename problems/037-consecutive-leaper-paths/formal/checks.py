"""Link the public statement sheet, exact theorem types and changed-proposition controls."""
import json
import os
import re
from lean_tools import FORMAL, ROOT, PROBLEM, require, digest, run, text_digest

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def exact_output(actual, wanted, label):
    if actual.splitlines() != wanted:
        found = actual.splitlines()
        idx = next((n for n, (a,b) in enumerate(zip(found,wanted)) if a != b),min(len(found),len(wanted)))
        raise ValueError(f"{label}: expected {len(wanted)} lines, received {len(found)}, "
                         f"first discrepancy {idx+1}: {found[idx:idx+1]} vs {wanted[idx:idx+1]}")


def check_referee(text, pins, claims, declarations, revision=None):
    # The linked and raw axiom reports must be complete and agree by name.
    lines = text.splitlines()
    n = len(claims) * 2
    require(len(pins) == len(declarations) > 0 and n > 0, "unexpected referee dimensions")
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
    require(all(n >= 1 for n in declarations.values()), "declaration inventory")
    middle.extend([f"PASS module axiom audit | {len(pins)} modules | {sum(declarations.values())} kernel declarations",
                   f"STATEMENT {label}/Statement.lean | sha256={digest(PROBLEM/'Statement.lean')}"])
    require(lines[-1] == f"PASS statement contracts | {len(claims)} exact theorem types", "missing referee conclusion")
    exact_output("\n".join(lines[n:-n-1]), middle, "compiled declarations and statement")


def descriptions():
    names = ["ExternalSpec.lean", "BoardSpec.lean"]
    if (FORMAL / "FullSpec.lean").exists():
        names.append("FullSpec.lean")
    return "\n\n".join((FORMAL / name).read_text(encoding="utf-8") for name in names)


def body(prop, docs):
    if re.fullmatch(r"ExternalSpec\.\w+", prop):
        key = "def " + prop.split(".")[1] + " : Prop :="
        require(docs.count(key) == 1, f"no unique definition of {prop}")
        return docs.split(key)[1].split("\n\n", 1)[0].strip()
    return prop


def spelling(prop, docs):
    # Display bare Prop aliases in full. No names from the proof
    # are read to infer the statement. Topology notation is scoped in Lean.
    expanded = body(prop, docs)
    if expanded == prop:
        return prop
    names = re.findall(r"^(?:noncomputable )?(?:def|abbrev) (\w+)\b", docs, re.M)
    qualify = r"(?<!\.)\b(?:" + "|".join(names) + r")\b"
    return re.sub(qualify, lambda m: "ExternalSpec." + m[0], expanded).replace("𝓝", "nhds")


def headers(inputs):
    docs = descriptions()
    return dict(imports=inputs["imports"], claims=[
        dict(c, type=spelling(c["type"], docs)) for c in inputs["claims"]])


def revised(inputs, alterations):
    docs = descriptions()
    claims = inputs["claims"]
    require(set(alterations) == {c["id"] for c in claims} and len(claims) == len(alterations),
            "incomplete altered types")
    changes = []
    for claim in claims:
        old, new = alterations[claim["id"]]
        prop = body(claim["type"], docs)
        require(old and old != new and prop.count(old) == 1, f"ambiguous edit {claim['id']}")
        changes.append(dict(claim, type=prop.replace(old, new)))
    return changes


def challenge(imports, changes):
    # Preserve the gate's actual kernel theorem lookup and .all comparison.
    # Drop the positive example and the two axiom reports per changed claim.
    from formal_gate import lean_source
    lines, expected = [], []
    for line in lean_source(imports, changes).splitlines():
        if line.startswith(("example : LemmaPublicationGateExpected", "#print axioms ")):
            continue
        if line.startswith("run_cmd "):
            target = changes[len(expected)]["theorem"]
            expected.append(f"Wrong.lean:{len(lines)+1}:0: error: {target} does not have the independently specified proposition")
        lines.append(line)
        if line == "set_option warningAsError true":
            lines.extend(["open ExternalSpec", "open scoped Topology"])
    require(len(expected) == len(changes), "missing negative checks")
    return "\n".join(lines) + "\n", expected


def check_program(imports, claims, constraint):
    inputs = json.loads((FORMAL / "specification.json").read_bytes())
    edits = json.loads((FORMAL / "alterations.json").read_bytes())
    require(headers(inputs) == dict(imports=imports, claims=claims), "independent specifications differ")
    source, wanted = challenge(imports, revised(inputs, edits))
    require(text_digest(source) == constraint, "negative source drift")
    return source, wanted


def reject(cmd, env, out, program):
    source, wanted = program
    with (out / "Wrong.lean").open("xb") as handle:
        handle.write(source.encode("utf-8"))
    result = run([*cmd, "Wrong.lean"], out, env, out / "wrong.log", expected=1)
    exact_output(result, wanted, "changed propositions")
    print(f"PASS {len(wanted)} exact named proposition rejections", flush=True)
