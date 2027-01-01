import PairEnd

/-!
A path through the leave. A successful answer is true. At each step one
eligible free label is chosen, and the answer is returned unchanged.
Thus an individual run uses at most one terminal neighborhood.
-/

namespace SimpleLeave

open Finset

universe u
variable {α : Type u} [DecidableEq α]

/-- With r steps available the current free rank is r + 2. -/
def follows (V : Finset α) (r : ℕ) : Finset α → ℕ → Family α → Bool → Prop :=
  Nat.rec (motive := fun _ => Finset α → ℕ → Family α → Bool → Prop)
    (fun A k E result =>
      ∃ x ∈ V \ A, (star E x).card = k - 1 ∧
        (result = true ↔ faces (pairBlock V A E x) A 2 ⊆ E))
    (fun j next A k E result =>
      ((∀ x ∈ V \ A, (star E x).card ≠ (j + 2) * (k - 1).choose (j + 2)) ∧
         result = true) ∨
        ∃ x ∈ V \ A, (star E x).card = (j + 2) * (k - 1).choose (j + 2) ∧
          next (insert x A) (k - 1) (star E x) result) r

/-- Every path gives the correct answer, and the correct answer has a path. -/
theorem path_iff (V : Finset α) (r : ℕ) (A : Finset α) (k : ℕ) (E : Family α)
    (ha : A ⊆ V) (hk : r + 2 < k) (he : E ⊆ faces V A (r + 2))
    (mass : E.card = (r + 2) * k.choose (r + 2))
    (checks : Checks V A k (r + 2) (r + 1) E) (b : Bool) :
    follows V r A k E b ↔ (b = true ↔ ∃! C, Solves V A k (r + 2) (r + 2) E C) := by
  induction r generalizing A k E with
  | zero =>
    constructor
    · rintro ⟨x, hx, degree, answer⟩
      exact answer.trans (pair_end ha hk he mass checks hx degree).symm
    · intro answer
      obtain ⟨x, hx, degree⟩ := pair_point ha hk he mass checks
      exact ⟨x, hx, degree, answer.trans (pair_end ha hk he mass checks hx degree)⟩
  | succ r ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have step (x : α) (hx : x ∈ V \ A)
        (deg : (star E x).card = (r + 2) * s.choose (r + 2)) :
        follows V r (insert x A) s (star E x) b ↔
          (b = true ↔ ∃! C, Solves V A (s + 1) (r + 3) (r + 3) E C) := by
      obtain ⟨hxV, hxA⟩ := mem_sdiff.mp hx
      have sub : insert x A ⊆ V := insert_subset_iff.mpr ⟨hxV, ha⟩
      have link : star E x ⊆ faces V (insert x A) (r + 2) := by
        intro T hT
        obtain ⟨hin, hxt⟩ := mem_filter.mp hT
        exact (next_face hxA).mpr ⟨he hin, hxt⟩
      have child := checks.child (d := r + 1) hxA (by omega)
      rw [ih _ _ _ sub (by omega) link deg child]
      exact iff_congr Iff.rfl (single_descent ha (by omega) hk he mass checks hx deg).symm
    change (((∀ x ∈ V \ A, (star E x).card ≠ (r + 2) * s.choose (r + 2)) ∧ b = true) ∨
      ∃ x ∈ V \ A, (star E x).card = (r + 2) * s.choose (r + 2) ∧
        follows V r (insert x A) s (star E x) b) ↔ _
    constructor
    · rintro (⟨absent, yes⟩ | ⟨x, hx, degree, result⟩)
      · exact ⟨fun _ => no_critical ha (by omega) hk he mass checks absent, fun _ => yes⟩
      · exact (step x hx degree).mp result
    · intro answer
      by_cases crit : ∃ x ∈ V \ A, (star E x).card = (r + 2) * s.choose (r + 2)
      · obtain ⟨x, hx, degree⟩ := crit
        exact Or.inr ⟨x, hx, degree, (step x hx degree).mpr answer⟩
      · have absent : ∀ x ∈ V \ A, (star E x).card ≠ (r + 2) * s.choose (r + 2) :=
          fun x hx degree => crit ⟨x, hx, degree⟩
        exact Or.inl ⟨absent, answer.mpr (no_critical ha (by omega) hk he mass checks absent)⟩

end SimpleLeave
