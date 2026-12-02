import Mathlib.Data.Finset.Sort
import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic

namespace Design16.CanonicalOrder

open Prod.Lex

/-- A membership-bit column, with a set member represented by one. -/
def membershipBits {m n : ℕ} (P : Fin n → Finset (Fin m)) (x : Fin m) :
    Lex (Fin n → ℕ) :=
  toLex (fun t => if x ∈ P t then 1 else 0)

private theorem exists_ordered_permutation {m : ℕ} {β : Type*} [LinearOrder β]
    (key : Fin m → β) :
    ∃ e : Equiv.Perm (Fin m), Monotone (key ∘ e) := by
  classical
  let f : Fin m ↪ (β ×ₗ Fin m) :=
    ⟨fun x => toLex (key x, x), fun x y h =>
      congrArg (fun z : β ×ₗ Fin m => (ofLex z).2) h⟩
  let U : Finset (Fin m) := Finset.univ
  let S := U.map f
  have hS : S.card = m := by simp [S, U]
  let o := S.orderIsoOfFin hS
  let u : U ≃ Fin m :=
    ⟨Subtype.val, fun x => ⟨x, by simp [U]⟩, fun _ => rfl, fun _ => rfl⟩
  let back := (U.equivMap f).symm
  let e : Equiv.Perm (Fin m) := o.toEquiv.trans (back.trans u)
  have he (i : Fin m) : f (e i) = (o i).val := by
    have h := (U.equivMap f).apply_symm_apply (o i)
    exact congrArg Subtype.val h
  refine ⟨e, fun i j hij => ?_⟩
  have h : f (e i) ≤ f (e j) := by
    rw [he, he]
    exact o.monotone hij
  exact Prod.Lex.monotone_fst_ofLex h

/-- A single point permutation puts the full membership-bit columns in nonincreasing
lexicographic order, keeping the original order of the sets. -/
theorem exists_antitone_membershipBits {m n : ℕ} (P : Fin n → Finset (Fin m)) :
    ∃ e : Equiv.Perm (Fin m), Antitone (membershipBits P ∘ e) := by
  let key : Fin m → (Lex (Fin n → ℕ))ᵒᵈ :=
    fun x => OrderDual.toDual (membershipBits P x)
  obtain ⟨e, he⟩ := exists_ordered_permutation key
  exact ⟨e, fun _ _ hij => he hij⟩

/-- In the same order at every step, a set meets each equal-prefix class in an
initial segment. The permutation sends new labels to their original points. -/
theorem exists_prefix_order {m n : ℕ} (P : Fin n → Finset (Fin m)) :
    ∃ e : Equiv.Perm (Fin m), ∀ {i j : Fin m}, i < j → ∀ {k : Fin n},
      (∀ t : Fin n, t < k → (e i ∈ P t ↔ e j ∈ P t)) →
        e j ∈ P k → e i ∈ P k := by
  classical
  obtain ⟨e, he⟩ := exists_antitone_membershipBits P
  refine ⟨e, fun {i j} hij {k} hprefix hj => ?_⟩
  by_contra hi
  have hlt : membershipBits P (e i) < membershipBits P (e j) := by
    refine ⟨k, fun t ht => ?_, ?_⟩
    · simp only [membershipBits, Pi.toLex_apply]
      by_cases hit : e i ∈ P t
      · simp [hit, (hprefix t ht).mp hit]
      · have miss : e j ∉ P t := fun h => hit ((hprefix t ht).mpr h)
        simp [hit, miss]
    · simp [membershipBits, hi, hj]
  exact (not_lt_of_ge (he hij.le)) hlt

end Design16.CanonicalOrder

#print axioms Design16.CanonicalOrder.exists_antitone_membershipBits
#print axioms Design16.CanonicalOrder.exists_prefix_order


