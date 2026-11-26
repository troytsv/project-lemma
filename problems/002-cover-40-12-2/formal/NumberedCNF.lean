import CoverCNF
import KernelLRAT
import Std.Sat.CNF.Relabel
import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT.Checker

/-! An injective numbering for the covering formula. The same Lean term can
be exported as DIMACS and supplied to the kernel-checked LRAT soundness theorem. -/
namespace CoverForty.CoverCNF
open Std.Sat

private abbrev Shapes (v k b : ℕ) :=
  ((Fin b × Fin v) ⊕ ((Fin b × (Fin k × Fin v)) ⊕ (Fin b × (Fin v × Fin v))))

private def shape : Var v k b → Shapes v k b
  | .member i x => .inl (i,x)
  | .slot i s x => .inr (.inl (i,s,x))
  | .witness i x y => .inr (.inr (i,x,y))

private def numbering (v k b : ℕ) :
    Shapes v k b ≃ Fin (b*v+(b*(k*v)+b*(v*v))) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def atomNumber (a : Var v k b) : ℕ := (numbering v k b (shape a)).val

theorem atomNumber_injective : Function.Injective (@atomNumber v k b) := by
  intro a d h
  have eq := (numbering v k b).injective (Fin.ext h)
  cases a <;> cases d <;> simp_all [shape]

def numbered (v k b : ℕ) : CNF Nat := (formula v k b).relabel atomNumber

theorem numbered_unsat_iff (v k b : ℕ) : (numbered v k b).Unsat ↔ ¬ Feasible v k b :=
  (CNF.unsat_relabel_iff (fun _ _ h => atomNumber_injective h)).trans (cnf_unsat_iff_infeasible v k b)

theorem infeasible_of_lrat {v k b : ℕ} (cert : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (valid : Std.Tactic.BVDecide.LRAT.check cert (numbered v k b) = true) : ¬ Feasible v k b :=
  (numbered_unsat_iff v k b).mp (Std.Tactic.BVDecide.LRAT.check_sound cert _ valid)

/-- End-to-end control using the identical encoding and external-proof checker. -/
theorem slot_pilot_infeasible : ¬ Feasible 2 1 1 := by
  apply (numbered_unsat_iff 2 1 1).mp
  have same : numbered 2 1 1 = CoverForty.LRATPilot.slotPilot := by
    apply CNF.Internal.ext_iff.mpr
    decide +kernel
  rw [same]
  exact CoverForty.LRATPilot.slotPilot_unsat

#print axioms slot_pilot_infeasible
#print axioms infeasible_of_lrat
#print axioms numbered_unsat_iff
end CoverForty.CoverCNF

/-- Export the exact numeric formula checked by the equivalence theorem.
Usage: lean --run NumberedCNF.lean v k b output.cnf -/
def main (args : List String) : IO Unit := do
  match args with
  | [v,k,b,path] =>
    match v.toNat?, k.toNat?, b.toNat? with
    | some v, some k, some b =>
      IO.FS.writeFile path (CoverForty.CoverCNF.numbered v k b).dimacs
    | _, _, _ => throw (IO.userError "expected three natural numbers")
  | _ => throw (IO.userError "expected v k b output.cnf")
