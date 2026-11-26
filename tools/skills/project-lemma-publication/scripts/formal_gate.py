"""Replay independently stated Lean contracts and audit their transitive axioms."""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path


AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "002-cover-40-12-2": {
        "no-fifteen": "PublicationSpec.noFifteen",
        "sixteen-construction": "PublicationSpec.sixteenConstruction",
        "exact-covering-number": "PublicationSpec.exactCoveringNumber",
        "family-classification": "PublicationSpec.familyClassification",
        "scaled-bipartite": "PublicationSpec.scaledBipartite",
        "nine-block-rigidity": "PublicationSpec.nineBlockRigidity",
        "nine-block-uniqueness": "PublicationSpec.nineBlockUnique",
        "mean-overlap-bonus": "PublicationSpec.meanBonus",
        "duplicate-or-fork": "PublicationSpec.duplicateOrFork",
        "all-scales-except-four": "PublicationSpec.scalesExceptFour",
        "at-most-nine-doubles": "PublicationSpec.atMostNineDoubles",
        "singleton-low-type": "PublicationSpec.existsSingletonLow",
        "triple-partner-matching": "PublicationSpec.tripleMatching",
        "doubled-witness-reduction": "PublicationSpec.doubledWitnessReduction",
        "four-residual-graphs": "PublicationSpec.fourLayoutReduction",
        "ten-point-cut-rank": "PublicationSpec.tenGroupHigh",
        "four-residual-bounds": "PublicationSpec.fourResidualBounds",
    },
}
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
CLAIM_ID = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")


def read_contracts(path):
    inventory = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(inventory, dict) or set(inventory) != {"imports", "claims"}:
        raise ValueError("expected an inventory with imports and claims")
    imports, claims = inventory["imports"], inventory["claims"]
    if not isinstance(imports, list) or not imports or not all(
        isinstance(module, str) and NAME.fullmatch(module) for module in imports
    ):
        raise ValueError("expected at least one valid Lean module import")
    if not isinstance(claims, list) or not claims:
        raise ValueError("at least one theorem contract is required")
    ids = set()
    theorems = set()
    for claim in claims:
        if not isinstance(claim, dict) or set(claim) != {"id", "theorem", "type"}:
            raise ValueError("each claim must provide an id, theorem name and exact Lean proposition")
        ident, theorem, prop = claim["id"], claim["theorem"], claim["type"]
        if not isinstance(ident, str) or not CLAIM_ID.fullmatch(ident) or ident in ids:
            raise ValueError(f"invalid or duplicate claim ID {ident!r}")
        if not isinstance(theorem, str) or not NAME.fullmatch(theorem) or theorem in theorems:
            raise ValueError(f"invalid or duplicate theorem name for {ident}")
        if not isinstance(prop, str) or not prop.strip():
            raise ValueError(f"missing proposition for {ident}")
        ids.add(ident)
        theorems.add(theorem)
    by_id = {claim["id"]: claim["type"] for claim in claims}
    for parent in path.resolve().parents:
        required = REQUIRED.get(parent.name, {})
        missing = required.keys() - ids
        if missing:
            raise ValueError(f"required theorem contracts missing for {parent.name}: {', '.join(sorted(missing))}")
        for ident, prop in required.items():
            if by_id[ident] != prop:
                raise ValueError(f"{ident} must use the independent proposition {prop}")
        if required and "PublicationSpec" not in imports:
            raise ValueError("Problem 002 requires importing the independent PublicationSpec module")
    return imports, claims


def lean_source(imports, claims):
    lines = ["import Lean", *(f"import {module}" for module in imports if module != "Lean"), "",
             "set_option warningAsError true"]
    for index, claim in enumerate(claims):
        theorem = claim["theorem"]
        expected = f"LemmaPublicationGateExpected{index}"
        lines.extend((f"-- {claim['id']}", f"def {expected} : Prop := (",
                      *[f"  {line}" for line in claim["type"].strip().splitlines()], ")",
                      "run_cmd Lean.Elab.Command.liftTermElabM do",
                      f"  let .thmInfo info ← Lean.getConstInfo ``{theorem}",
                      f'    | throwError "{theorem} must be a kernel theorem"',
                      f"  unless ← Lean.Meta.withTransparency .all (Lean.Meta.isDefEq info.type (Lean.mkConst ``{expected})) do",
                      f'    throwError "{theorem} does not have the independently specified proposition"',
                      f"example : {expected} := @{theorem}",
                      f"#print axioms {theorem}", f"#print axioms {expected}"))
    return "\n".join(lines) + "\n"


def audit(path, command):
    imports, claims = read_contracts(path)
    with tempfile.TemporaryDirectory(prefix="lemma-contracts-") as temp:
        source = Path(temp) / "PublicationGate.lean"
        source.write_text(lean_source(imports, claims), encoding="utf-8")
        result = subprocess.run([*command, str(source)], capture_output=True, encoding="utf-8",
                                errors="replace", check=False)
    if result.returncode:
        raise ValueError(f"Lean contract check failed ({result.returncode})\n{result.stdout}{result.stderr}")
    for index, claim in enumerate(claims):
        theorem = claim["theorem"]
        for name in (theorem, f"LemmaPublicationGateExpected{index}"):
            reports = re.findall(rf"'{re.escape(name)}' (?:depends on axioms: \[([^\]]*)\]|"
                                 rf"(does not depend on any axioms))", result.stdout)
            if len(reports) != 1:
                raise ValueError(f"expected one axiom report for {name}\n{result.stdout}{result.stderr}")
            names, _ = reports[0]
            axioms = {axiom.strip() for axiom in names.split(",")} if names else set()
            unexpected = axioms - AXIOMS
            if unexpected:
                raise ValueError(f"{name} uses disallowed axioms: {', '.join(sorted(unexpected))}")
            print(f"{claim['id']} | {name} | axioms: {', '.join(sorted(axioms)) or 'none'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("lean", nargs=argparse.REMAINDER, help="Lean command and arguments after --")
    args = parser.parse_args()
    try:
        if not args.lean:
            parser.error("provide a Lean command after --")
        audit(args.inventory, args.lean)
    except (ValueError, OSError) as exc:
        parser.exit(1, f"Formal publication gate blocked: {exc}\n")
    print("Lean theorem contracts and axiom checks passed.")


if __name__ == "__main__":
    main()
