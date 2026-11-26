import KernelLRAT
import CoveringNumber
import Mathlib.Tactic

namespace CoverForty.LRATPilot
open Std.Sat

private def assignment (U V : Finset (Fin 3)) (i : Nat) : Bool :=
  let block := if i < 3 then U else V
  match i % 3 with
  | 0 => decide (0 ∈ block ∧ 1 ∈ block)
  | 1 => decide (0 ∈ block ∧ 2 ∈ block)
  | _ => decide (1 ∈ block ∧ 2 ∈ block)

-- The truth-table bridge covers all 8×8 ordered block choices, including
-- undersized and repeated blocks. The SAT solver supplies only the exclusion.
private theorem alignment : ∀ U V : Finset (Fin 3), U.card ≤ 2 → V.card ≤ 2 →
    (formula.Sat (assignment U V) ↔
      ∀ x y : Fin 3, x ≠ y → (x ∈ U ∧ y ∈ U) ∨ (x ∈ V ∧ y ∈ V)) := by
  unfold CNF.Sat
  decide +kernel

theorem no_two_blocks : ¬ CoverForty.Feasible 3 2 2 := by
  rintro ⟨B,cap,cover⟩
  have sat := (alignment (B 0) (B 1) (cap 0) (cap 1)).mpr (by
    intro x y ne
    obtain ⟨i,hi⟩ := cover x y ne
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi)
  exact Bool.noConfusion (sat.symm.trans (pilot_unsat _))

#print axioms no_two_blocks
end CoverForty.LRATPilot
