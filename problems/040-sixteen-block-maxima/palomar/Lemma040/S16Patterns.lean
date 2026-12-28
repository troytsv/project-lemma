module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

@[expose] public section

set_option autoImplicit false

namespace Sparse16
open Finset

/-- A nonempty family has a maximum if the objective depends only on finitely many tests. -/
theorem by_pattern {W J K : Type} [LinearOrder K] [DecidableEq J]
    (X : Finset J) (p : W → J → Prop) (f : W → K) (ok : W → Prop)
    (live : ∃ w, ok w)
    (unique : ∀ u, ok u → ∀ v, ok v → (∀ x ∈ X, p u x ↔ p v x) → f u = f v) :
    ∃ w, ok w ∧ ∀ v, ok v → f v ≤ f w := by
  induction X using Finset.induction_on generalizing ok with
  | empty =>
    obtain ⟨w, hw⟩ := live
    exact ⟨w, hw, fun v hv =>
      le_of_eq (unique v hv w hw fun x hx => (Finset.notMem_empty x hx).elim)⟩
  | @insert x _s _ ih =>
    have best (q : W → Prop) (same : ∀ u, q u → ∀ v, q v → (p u x ↔ p v x))
        (hit : ∃ u, ok u ∧ q u) :
        ∃ u, (ok u ∧ q u) ∧ ∀ v, (ok v ∧ q v) → f v ≤ f u := by
      refine ih (fun v => ok v ∧ q v) hit ?_
      intro u hu v hv agree
      apply unique u hu.1 v hv.1
      intro y hy
      rcases mem_insert.mp hy with rfl | hs
      · exact same u hu.2 v hv.2
      · exact agree y hs
    have pos := best (fun u => p u x) (fun _ hu _ hv => ⟨fun _ => hv, fun _ => hu⟩)
    have neg := best (fun u => ¬ p u x)
      (fun _ hu _ hv => ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩)
    by_cases hp : ∃ u, ok u ∧ p u x
    · obtain ⟨a, ha, ma⟩ := pos hp
      by_cases hn : ∃ u, ok u ∧ ¬ p u x
      · obtain ⟨b, hb, mb⟩ := neg hn
        rcases le_total (f a) (f b) with hab | hba
        · refine ⟨b, hb.1, ?_⟩
          intro v hv
          by_cases h : p v x
          · exact (ma v ⟨hv, h⟩).trans hab
          · exact mb v ⟨hv, h⟩
        · refine ⟨a, ha.1, ?_⟩
          intro v hv
          by_cases h : p v x
          · exact ma v ⟨hv, h⟩
          · exact (mb v ⟨hv, h⟩).trans hba
      · exact ⟨a, ha.1, fun v hv => ma v ⟨hv, Classical.byContradiction fun h => hn ⟨v, hv, h⟩⟩⟩
    · have absent (v : W) (hv : ok v) : ¬ p v x := fun h => hp ⟨v, hv, h⟩
      obtain ⟨w, hw⟩ := live
      obtain ⟨b, hb, mb⟩ := neg ⟨w, hw, absent w hw⟩
      exact ⟨b, hb.1, fun v hv => mb v ⟨hv, absent v hv⟩⟩

end Sparse16
