import TwentyAll

namespace ReadShort

open Finset

def Verdict (n : ℕ) : Prop :=
  ∀ C : Finset (Finset (Fin 20)), C.card = n →
    (∀ B ∈ C, B.card = 6) →
    (∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2) →
    ∃! D : Finset (Finset (Fin 20)), C ⊆ D ∧ D.card = 40 ∧
      (∀ B ∈ D, B.card = 6) ∧
      (∀ B ∈ D, ∀ A ∈ D, B ≠ A → (B ∩ A).card ≤ 2)

theorem result : Verdict 39 := by
  intro C n six small
  exact Twenty.unique_forty ⟨six, small⟩ n

example : Verdict 39 := result

theorem unique_row (C : Finset (Finset (Fin 20))) (n : C.card = 39)
    (six : ∀ B ∈ C, B.card = 6)
    (small : ∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2) :
    ∃! A : Finset (Fin 20), A ∉ C ∧ (∀ B ∈ insert A C, B.card = 6) ∧
      (∀ B ∈ insert A C, ∀ E ∈ insert A C, B ≠ E → (B ∩ E).card ≤ 2) :=
  Twenty.just_one ⟨six, small⟩ n

theorem actual_row (C : Finset (Finset (Fin 20))) (n : C.card = 39)
    (six : ∀ B ∈ C, B.card = 6)
    (small : ∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2) :
    let A := (univ : Finset (Fin 20)).filter (fun i => (C.filter (fun B => i ∈ B)).card = 11)
    A.card = 6 ∧ A ∉ C ∧ (insert A C).card = 40 ∧
      (∀ B ∈ insert A C, B.card = 6) ∧
      (∀ B ∈ insert A C, ∀ E ∈ insert A C, B ≠ E → (B ∩ E).card ≤ 2) :=
  Twenty.fortieth ⟨six, small⟩ n

end ReadShort
