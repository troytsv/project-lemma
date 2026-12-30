import LineProof
import LineLinks

/-! Specialize the single-index premise to the proved exact-load theorem. -/
namespace CriticalJoin.Links
open Finset
set_option autoImplicit false
universe u w

theorem supply (α : Type u) (ι : Type w) {r : ℕ} (hr : 4 ≤ r) : ExactLine α ι r := by
  intro _ I F W x nn loads
  exact Lines.exact_line hr nn loads

variable {α : Type u} {ι : Type w} {k t r : ℕ}

/-- The application on meeting IDs, with no rank or line prerequisite. -/
theorem meeting_line (hr : 4 ≤ r)
    (P : Finset ι) (M : Finset α) (B : α → Finset ι)
    (ht : 1 ≤ t) (htk : t ≤ k) (hk : k < P.card)
    (seats : ∀ q ∈ M, B q ⊆ P ∧ (B q).card = k)
    (all_t : ∀ T ⊆ P, T.card = t → ∃ q ∈ M, T ⊆ B q) :
    ((t : ℝ) + 1) * ((P.card : ℝ) - k) ≤
      Lines.a r * P.card + Lines.b r * M.card * ((P.card : ℝ) - k) :=
  schedule_line hr (supply α ι hr) P M B ht htk hk seats all_t

/-- One index and any number of integer-rounded links. -/
theorem from_line {D r v k t z : ℕ} (hr : 4 ≤ r)
    (ht : 1 ≤ t) (htk : t ≤ k) (hk : k < v) (ok : Pass D r v k t z) (d : ℕ) :
    Lower α ι (v+d) (k+d) (t+d) (rise v k (z+1) d) :=
  certificate hr (supply α ι hr) ht htk hk ok d

theorem meeting105 (P : Finset ι) (M : Finset α) (B : α → Finset ι) (size : P.card = 2000)
    (seats : ∀ q ∈ M, B q ⊆ P ∧ (B q).card = 1900)
    (all_t : ∀ T ⊆ P, T.card = 37 → ∃ q ∈ M, T ⊆ B q) :
    105 ≤ M.card :=
  seed (D := 1000000000000) (z := 104) (k := 1900) (v := 2000) (t := 37)
    (r := 6) (by decide) (supply α ι (by decide)) (by decide) (by decide)
    (by decide) (by unfold Pass; decide +kernel) P M B size seats all_t

theorem meeting3744 (P : Finset ι) (M : Finset α) (B : α → Finset ι) (size : P.card = 2000)
    (seats : ∀ q ∈ M, B q ⊆ P ∧ (B q).card = 1900)
    (all_t : ∀ T ⊆ P, T.card = 100 → ∃ q ∈ M, T ⊆ B q) :
    3744 ≤ M.card :=
  schedule3744 (supply α ι (by decide)) P M B size seats all_t

end CriticalJoin.Links
