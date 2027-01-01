import TwentyCap
import TwentyOdd
import TwentyData

/- Direct statements on points and blocks. A relabelling may reorder all forty rows. -/
namespace ReadTwenty

theorem bound (C : Finset (Finset (Fin 20)))
    (hsize : ∀ B ∈ C, B.card = 6)
    (hcap : ∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card ≤ 2) :
    C.card ≤ 40 :=
  Twenty.upper (C := C) ⟨hsize, hcap⟩

theorem meetings (C : Finset (Finset (Fin 20))) (n : C.card = 40)
    (hsize : ∀ B ∈ C, B.card = 6)
    (hcap : ∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card ≤ 2) :
    ∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card % 2 = 0 :=
  Twenty.even_meet (C := C) ⟨n, hsize, hcap⟩

theorem mixed :
    Twenty.mixedCode.card = 40 ∧
    (∀ B ∈ Twenty.mixedCode, B.card = 6) ∧
    (∀ B ∈ Twenty.mixedCode, ∀ D ∈ Twenty.mixedCode, B ≠ D → (B ∩ D).card ≤ 2) :=
  Twenty.mixed_opt

theorem plain :
    Twenty.plainCode.card = 40 ∧
    (∀ B ∈ Twenty.plainCode, B.card = 6) ∧
    (∀ B ∈ Twenty.plainCode, ∀ D ∈ Twenty.plainCode, B ≠ D → (B ∩ D).card ≤ 2) :=
  Twenty.plain_opt

theorem parity :
    (∃ T : Finset (Fin 20), T.card % 2 = 1 ∧
      ∀ B ∈ Twenty.plainCode, (B ∩ T).card % 2 = 0) ∧
    (∃ F : Finset (Finset (Fin 20)), F ⊆ Twenty.mixedCode ∧
      ∀ i : Fin 20, (F.filter (fun B => i ∈ B)).card % 2 = 1) :=
  ⟨Twenty.plain_test, Twenty.mixed_sum⟩

theorem no_renaming :
    ¬ ∃ e : Equiv.Perm (Fin 20), ∀ B : Finset (Fin 20),
      B ∈ Twenty.mixedCode ↔ B.image e ∈ Twenty.plainCode :=
  Twenty.separate Twenty.mixed_sum Twenty.plain_test

theorem counterexample :
    ∃ C D : Finset (Finset (Fin 20)),
      (C.card = 40 ∧ (∀ B ∈ C, B.card = 6) ∧
        (∀ B ∈ C, ∀ A ∈ C, B ≠ A → (B ∩ A).card ≤ 2)) ∧
      (D.card = 40 ∧ (∀ B ∈ D, B.card = 6) ∧
        (∀ B ∈ D, ∀ A ∈ D, B ≠ A → (B ∩ A).card ≤ 2)) ∧
      ¬ ∃ e : Equiv.Perm (Fin 20), ∀ B : Finset (Fin 20), B ∈ C ↔ B.image e ∈ D :=
  ⟨Twenty.mixedCode, Twenty.plainCode, mixed, plain, no_renaming⟩

def Verdict (yes : Bool) : Prop :=
  (∃ e : Equiv.Perm (Fin 20), ∀ B : Finset (Fin 20),
    B ∈ Twenty.mixedCode ↔ B.image e ∈ Twenty.plainCode) ↔ yes = true

theorem result : Verdict false := by
  exact ⟨fun h => (no_renaming h).elim, fun h => by cases h⟩

example : Verdict false := result

end ReadTwenty
