"""Render the referee-facing Lean propositions from the exact contract inventory."""

import argparse
import textwrap
from pathlib import Path

from formal_gate import read_contracts


ROOT = Path(__file__).resolve().parents[4]
MODEL_IMPORTS = {
    "001": (
        "Mathlib.Algebra.Order.Archimedean.Real.Basic",
        "Mathlib.Data.Finset.Lattice.Fold",
        "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    ),
    "002": ("PublicationSpec", "OriginalFrameSpec"),
    "003": ("Specification",),
    "004": ("Specification",),
    "005": ("Specification",),
    "006": ("Specification", "Spectrum"),
    "007": ("Specification",),
    "008": ("Physical",),
    "009": ("Path",),
    "010": ("Rectangle",),
    "011": ("Rectangle", "GridVariation", "ShortfallPSD"),
    "012": ("NearDesign", "TripleDeck", "Physical", "CyclicSpec", "SetIncidence",
            "Mathlib.GroupTheory.Perm.Cycle.Type"),
    "013": ("HalvingExhaust", "Pentagons", "PolakExample"),
    "014": ("Spec014", "SubgroupSpec014", "SpanSpec014", "CosetSpec014"),
    "015": ("PeriodInsertion",),
    "016": ("Physical", "CharacterDefs"),
    "017": ("L14.Witness",),
}


MODEL_GUIDE = {
    "001": ("A point has load equal to the sum of the weights of its incident sets.",
            "The scaled covering claims state pair coverage and block size directly."),
    "002": ("See `formal/PublicationSpec.lean` for `pairCover` (covering every pair),",
            "`coveringNumber` (the least block count), and the residual hypotheses.",
            "See `formal/OriginalFrameSpec.lean` for the original-frame classifications."),
    "003": ("See `formal/Specification.lean` for the literal statements",
            "`fourPointTopBand`, `fourPointReflectionBound`, and `sharpAtSeventeen`."),
    "004": ("See `formal/Specification.lean` for `progressionFree` and the sets",
            "`reflected` (2B−B), `restricted` (a+b with a≠b), and `sums`."),
    "005": ("See `formal/Chomp.lean` for legal positions and moves, and",
            "`formal/Specification.lean` for `WinsBy` and `SecondWins`."),
    "006": ("See `formal/Geometry.lean` for `graph` on n layers of 19 vertices",
            "and `formal/Specification.lean` for the adjacency kernel and orbit counts."),
    "007": ("See `formal/Specification.lean`. `BasisSizes G` is the set of cardinalities",
            "of subsets whose quotients cover all of G."),
    "008": ("See `formal/Physical.lean` for `petersen`, `Admissible`, and",
            "`HasGapLabeling`. Admissibility requires unequal neighbor-label gaps at adjacent vertices."),
    "009": ("See `formal/Path.lean` for `HasZebraPath`, including cell adjacency,",
            "path simplicity and the move with coordinate differences 2 and 3."),
    "010": ("See `formal/Rectangle.lean` for `Rectangle.pos` (a symbol's position",
            "in a row) and `imbalance` (the sum of centered absolute pair distances)."),
    "011": ("See `formal/upstream010/Rectangle.lean` for `Rectangle.pos` and",
            "`imbalance`. See `formal/RankBridge.lean` for `rankGap`, `rankInterp`, and",
            "`gridMoment`, and `formal/ShortfallPSD.lean` for `corrAt`."),
    "012": ("See `formal/Physical.lean` and `formal/CyclicSpec.lean` for the",
            "incidence model. `formal/NearDesign.lean` records the finite witness as bitmasks."),
    "013": ("See `formal/PhysicalLee.lean` and `formal/PolakExample.lean` for the",
            "finite-set designs, and `formal/HalvingParity.lean` for the `hostOf` family."),
    "014": ("See `formal/Spec014.lean` for the dihedral basis and subgroup claims,",
            "and `formal/SpanSpec014.lean` and `formal/CosetSpec014.lean` for the",
            "progression and coset contracts."),
    "015": ("See `formal/Physical.lean` for `petersen` and `HasGapLabeling`,",
            "and `formal/PeriodInsertion.lean` for `matchingPrefix` and `insertBlock`."),
    "016": ("See `formal/Physical.lean` for `petersen`, `Admissible` and",
            "`HasGapLabeling`, and `formal/CharacterDefs.lean` for `Outer` and `Inner`.",
            "Vertices have a cyclic index and a rim flag. For example, the two",
            "rims in P(10,2) step by 1 and 2, and spokes join equal indices.",
            "Admissibility compares neighbor-label gaps along every edge."),
    "017": ("See `formal/L14/Sparse.lean` for `Intersecting` and vertex `load`",
            "and `formal/L14/Witness.lean` for `witness` and `witnessWeight`."),
    "018": ("The covering model is a family of at most fourteen blocks, each of",
            "size at most k, that covers every distinct pair. See `formal/Mills018/Cover.lean`",
            "for `Admits` and `formal/L14/Witness.lean` for the labelled Barker witness."),
}


def claim_name(claim):
    return "claim_" + claim["id"].replace("-", "_")


def render(problem, imports, claims):
    number = problem.name[:3]
    model_imports = MODEL_IMPORTS.get(number, imports)
    lines = [
        *[f"import {module}" for module in model_imports],
        "",
        "/-!",
        f"# Problem {number} · referee statements",
        "",
        "These propositions state the exact contracts. Each comment identifies",
        "the corresponding theorem in the proof sources under `formal/`.",
        "This file declares propositions only. Imports may also contain proofs.",
        "",
        *MODEL_GUIDE.get(number, ("Model definitions are in the imports above.",)),
        "-/",
        "",
    ]
    if number == "001":
        lines.extend(("open Finset", ""))
    lines.extend(("set_option warningAsError true", "", "namespace RefereeStatement", ""))
    for claim in claims:
        lines.append(f"/-- Proof: `{claim['theorem']}`. -/")
        lines.append(f"def {claim_name(claim)} : Prop :=")
        for line in claim["type"].strip().splitlines():
            lines.extend(textwrap.wrap(line, width=100, initial_indent="  ",
                                       subsequent_indent="    ", break_long_words=False,
                                       break_on_hyphens=False))
        lines.append("")
    lines.extend(("end RefereeStatement", ""))
    return "\n".join(lines)


def contract_inventory(problem):
    if problem.name.startswith("001-"):
        return problem / "theorem-contracts.json"
    return problem / "formal/theorem-contracts.json"


def statement_path(problem):
    if problem.name.startswith("002-"):
        return problem.parents[1] / "docs/papers/002/Statement.lean"
    return problem / "Statement.lean"


def check_statement(problem):
    inventory = contract_inventory(problem)
    imports, claims = read_contracts(inventory)
    statement = statement_path(problem)
    expected = render(problem, imports, claims)
    if statement.read_text(encoding="utf-8") != expected:
        raise ValueError(f"{statement}: differs from the exact contract inventory")
    return statement, imports, claims


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the checked-in statement files")
    args = parser.parse_args()
    for problem in sorted((ROOT / "problems").glob("[0-9][0-9][0-9]-*")):
        if not problem.is_dir():
            continue
        if args.write:
            imports, claims = read_contracts(contract_inventory(problem))
            statement = statement_path(problem)
            statement.parent.mkdir(parents=True, exist_ok=True)
            statement.write_text(render(problem, imports, claims), encoding="utf-8", newline="\n")
        statement, _, claims = check_statement(problem)
        print(f"{statement.relative_to(ROOT).as_posix()} | {len(claims)} exact propositions")


if __name__ == "__main__":
    main()
