import TwentySampleModel
import PackingWitness

namespace CoverForty.TwentySample
open Incidence SmallCore GradedPrice

def numericCharge (rows : List ℕ) (a : ℕ) : ℕ :=
  (rows.map (maskExtra a)).sum

def numericLoad (rows : List ℕ) (i : Block) : ℕ :=
  (rows.map (fun m => bitUse m i)).sum

/-- Reject missing intersections, excess above eight, and column load above twelve.
The list retains one entry for each physical copy. -/
def numericPrefixCheck (rows : List ℕ) : Bool :=
  (rows.all (fun a => decide (numericCharge rows a ≤ 8) &&
    rows.all (fun b => (a &&& b) != 0))) &&
  (List.finRange 15).all (fun i => decide (numericLoad rows i ≤ 12))

theorem numericPrefixCheck_of_good {rows : List ℕ} (good : PrefixGood (rowsOfMasks rows)) :
    numericPrefixCheck rows = true := by
  have valid := resourceFit_of_good good
  unfold numericPrefixCheck
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro a ha
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩
    · by_contra! large
      exact (BadPacking.charge a).refutes ⟨ha,large⟩ valid
    · intro b hb
      apply bne_iff_ne.mpr
      intro h
      exact (BadPacking.miss a b).refutes ⟨ha,hb,h⟩ valid
  · intro i _
    apply decide_eq_true
    by_contra! large
    exact (BadPacking.load i).refutes large valid

theorem numericCharge_le_of_check {rows : List ℕ} {a : ℕ}
    (checked : numericPrefixCheck rows = true) (present : a ∈ rows) :
    numericCharge rows a ≤ 8 := by
  have checks := (Bool.and_eq_true_iff.mp checked).1
  have atRow := List.all_eq_true.mp checks a present
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp atRow).1
theorem numericPrefixCheck_of_sample {d : ℕ} {R : Fin 5 → ℕ} {M : Prefix}
    (model : SampleModel d R M) {rows : List ℕ} (inside : rowsOfMasks rows ≤ M) :
    numericPrefixCheck rows = true :=
  numericPrefixCheck_of_good (prefixGood_mono model.2.1 inside)

example : numericPrefixCheck [15,15,113,113] = true := by decide +kernel
example : numericPrefixCheck [15,15,15,113,113] = false := by decide +kernel
example : numericPrefixCheck [15,240] = false := by decide +kernel

#print axioms numericPrefixCheck_of_good
#print axioms numericPrefixCheck_of_sample
end CoverForty.TwentySample
