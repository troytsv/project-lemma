import LineCertificate

/-!
The two large examples check only closed natural-number computations.
The second has a single premise at index 52. No coefficient on the reals
is unfolded at that index.
-/
namespace CriticalJoin.Links
open Finset
set_option autoImplicit false
universe u w

theorem bottom88 (α : Type u) (ι : Type w) :
    Lower α ι 1934 1834 34 88 :=
  seed (D := 21) (z := 87) (by decide) (initial α ι)
    (by decide) (by decide) (by decide) (by unfold Pass; decide +kernel)

theorem bottom1023 {α : Type u} {ι : Type w} (exact_line : ExactLine α ι 52) :
    Lower α ι 1975 1875 75 1023 :=
  seed (D := 1000000000000) (z := 1022) (by decide) exact_line
    (by decide) (by decide) (by decide) (by unfold Pass; decide +kernel)

theorem lower3063 (α : Type u) (ι : Type w) : Lower α ι 2000 1900 100 3063 := by
  have h := iterate (by decide) (bottom88 α ι) 66
  rw [show rise 1934 1834 88 66 = 3063 by decide +kernel] at h
  exact h

theorem lower3744 {α : Type u} {ι : Type w} (exact_line : ExactLine α ι 52) :
    Lower α ι 2000 1900 100 3744 := by
  have h := iterate (by decide) (bottom1023 exact_line) 25
  rw [show rise 1975 1875 1023 25 = 3744 by decide +kernel] at h
  exact h

theorem schedule3063 {α : Type u} {ι : Type w}
    (P : Finset ι) (M : Finset α) (B : α → Finset ι) (size : P.card = 2000)
    (seats : ∀ q ∈ M, B q ⊆ P ∧ (B q).card = 1900)
    (all_t : ∀ T ⊆ P, T.card = 100 → ∃ q ∈ M, T ⊆ B q) :
    3063 ≤ M.card :=
  lower3063 α ι P M B size seats all_t

theorem schedule3744 {α : Type u} {ι : Type w} (exact_line : ExactLine α ι 52)
    (P : Finset ι) (M : Finset α) (B : α → Finset ι) (size : P.card = 2000)
    (seats : ∀ q ∈ M, B q ⊆ P ∧ (B q).card = 1900)
    (all_t : ∀ T ⊆ P, T.card = 100 → ∃ q ∈ M, T ⊆ B q) :
    3744 ≤ M.card :=
  lower3744 exact_line P M B size seats all_t

end CriticalJoin.Links
