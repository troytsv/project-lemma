"""Generate the rank-aware, 131-leaf price certificate for the first seven-core."""
import argparse
import json
from pathlib import Path
from lean_branch_price import tree, vector

directory = Path(__file__).resolve().parent
entry = json.loads((directory / "rank-seven.json").read_text(encoding="utf-8"))[0]
core = entry["core"]
short = [m for m in range(2**15) if m.bit_count() < 4 and all(m & j for j in core)]
source = f"""-- Generated from rank-seven.json by lean_rank_seven.py.
import BranchPrice

namespace CoverForty.BranchPrice
open Incidence

def seven1Masks : Fin 7 → Nat := {vector(core)}

private def short : List Nat := {short}

private def proofTree : Tree 7 :=
{tree(entry["proof"], 7)}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : proofTree.Valid (fun j => maskRow (seven1Masks j))
    ((short.map complementMask).foldl refinePool (initialPool seven1Masks)) := by
  decide +kernel

theorem exclude_seven1 {{B : Blocks}} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (slots : Fin 7 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = maskRow (seven1Masks j)) : False :=
  exclude_with_short_masks cap cov seven1Masks (by decide +kernel) slots realizes
    short (by decide +kernel) proofTree checked

#print axioms exclude_seven1
end CoverForty.BranchPrice
"""
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Scratch Lean source for the ungraded experiment")
    parser.parse_args().output.write_text(source, encoding="utf-8")
