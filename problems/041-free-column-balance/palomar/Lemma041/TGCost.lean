module

public import Lemma041.TGLower
public import Lemma041.TGUpper

@[expose] public section

/-! The two thresholds use arbitrary budgets, including zero. -/

namespace TestGraph
open Finset

variable {V E I : Type*}

private theorem index_rows [Fintype I] {P : E → Finset V} {A : I → Row E}
    (h : Valid P A) :
    ∃ B : Fin (Fintype.card I) → Row E, Valid P B ∧ (Balanced A → Balanced B) := by
  let e := Fintype.equivFin I
  let B : Fin (Fintype.card I) → Row E := fun i => A (e.symm i)
  have hcount (a : Bool) : countU A a = countU B a := by
    apply Finset.card_equiv e
    intro i
    simp [B]
  refine ⟨B, ⟨fun i => h.1 (e.symm i), ?_⟩, ?_⟩
  · intro i j hij a b hab
    obtain ⟨r, hr, hs⟩ := h.2 i j hij a b hab
    exact ⟨e r, by simpa [B] using hr, by simpa [B] using hs⟩
  · unfold Balanced
    rw [hcount false, hcount true]
    exact id

variable [Fintype V] [DecidableEq V] {P : E → Finset V}

theorem ordinary_iff (g : Good P) (b : ℕ) :
    (∃ m : ℕ, m ≤ Fintype.card V + b ∧ ∃ A : Fin m → Row E, Valid P A) ↔
    ∃ D : Finset V, D.card ≤ b ∧ ∃ c : V → Bool, Proper P D c := by
  constructor
  · rintro ⟨m, hm, A, hA⟩
    obtain ⟨D, c, hcost, hp, _⟩ := lower g hA
    rw [Fintype.card_fin] at hcost
    exact ⟨D, by omega, c, hp⟩
  · rintro ⟨D, hD, c, hp⟩
    obtain ⟨B, hB, _⟩ := index_rows (upper g hp)
    exact ⟨Fintype.card (V ⊕ ↥D), by rw [build_size]; omega, B, hB⟩

theorem balanced_iff (g : Good P) (b : ℕ) :
    (∃ m : ℕ, m ≤ Fintype.card V + b ∧ ∃ A : Fin m → Row E, Valid P A ∧ Balanced A) ↔
    ∃ D : Finset V, D.card ≤ b ∧ ∃ c : V → Bool, Proper P D c ∧ EvenClasses D c := by
  constructor
  · rintro ⟨m, hm, A, hA, hb⟩
    obtain ⟨D, c, hcost, hp, he⟩ := lower g hA
    rw [Fintype.card_fin] at hcost
    exact ⟨D, by omega, c, hp, he hb⟩
  · rintro ⟨D, hD, c, hp, he⟩
    obtain ⟨B, hB, hb⟩ := index_rows (upper g hp)
    exact ⟨Fintype.card (V ⊕ ↥D), by rw [build_size]; omega,
      B, hB, hb ((build_balanced P D c).2 he)⟩

end TestGraph
