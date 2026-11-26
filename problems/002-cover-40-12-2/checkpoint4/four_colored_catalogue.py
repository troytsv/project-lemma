"""Quotient the five-line catalogue by the choice of its one singleton type."""
from itertools import permutations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "formal"


def vector(numbers):
    return "![" + ",".join(map(str, numbers)) + "]"


def column_signatures(rows):
    return [sum(((mask >> i) & 1) << j for j, mask in enumerate(rows)) for i in range(15)]


def transport(source, target, mark):
    src = column_signatures(source)
    for row_perm in permutations(range(5)):
        if row_perm[mark] != 4:
            continue
        dst = column_signatures([target[i] for i in row_perm])
        if sorted(src) != sorted(dst):
            continue
        col_perm = [None] * 15
        for signature in set(src):
            a = [i for i in range(15) if src[i] == signature]
            b = [i for i in range(15) if dst[i] == signature]
            for i, j in zip(a, b):
                col_perm[i] = j
        return row_perm, col_perm
    return None


def colored_tables():
    layouts = json.loads((HERE.parent / "checkpoint2/enumeration/five_line_representatives.json").read_bytes())
    # The even configuration is removed separately by the physical parity theorem.
    viable = [layouts[i] for i in (0, 2, 3)]
    targets = []
    proofs = []
    for source in viable:
        for mark in range(5):
            for target in targets:
                witness = transport(source, target, mark)
                if witness is not None:
                    break
            else:
                target = [m for i, m in enumerate(source) if i != mark] + [source[mark]]
                targets.append(target)
                witness = transport(source, target, mark)
            rows, coords = witness
            proofs.extend([f"    · exact build {vector(target)} (by decide +kernel) {vector(rows)}",
                           f"        {vector(coords)} (by unfold Function.Injective; decide +kernel)",
                           "        (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)"])
    return viable, targets, proofs


def main():
    viable, targets, proofs = colored_tables()
    header = """import FiveSurvivors

namespace CoverForty.CoreExtend
open Finset Incidence

"""
    header += "def fourSources : List (Masks 5) := [" + ",".join(map(vector, viable)) + "]\n"
    header += "def markedFour : List (Masks 5) := [" + ",".join(map(vector, targets)) + "]\n"
    header += """
def movesMark (R : Masks 5) (j : Fin 5) : Prop :=
    ∃ S ∈ markedFour, ∃ ρ : Equiv.Perm (Fin 5), ∃ η : Equiv.Perm Block,
      ρ j = 4 ∧ ∀ i, (decode R i).map η.toEmbedding = decode S (ρ i)

private theorem build {R : Masks 5} {j : Fin 5} (S : Masks 5) (mem : S ∈ markedFour)
    (f : Fin 5 → Fin 5) (g : Block → Block) (fi : Function.Injective f) (gi : Function.Injective g)
    (mark : f j = 4) (rows : ∀ i, (decode R i).image g = decode S (f i)) : movesMark R j := by
  let ρ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  let η := Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)
  exact ⟨S,mem,ρ,η,mark,fun i => (map_eq_image η.toEmbedding _).trans (rows i)⟩

theorem marked_four_complete {R : Masks 5} (mem : R ∈ fourSources) (j : Fin 5) : movesMark R j := by
  simp only [fourSources,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
"""
    for i in range(3):
        header += "  · fin_cases j\n" + "\n".join(proofs[15*i:15*(i+1)]) + "\n"
    header += "\n#print axioms marked_four_complete\nend CoverForty.CoreExtend\n"
    (FORMAL / "FourColoredTable.lean").write_text(header, encoding="utf-8")
    print(len(targets), "colored representatives,", len(proofs)//3, "verified transport obligations")


if __name__ == "__main__":
    main()
