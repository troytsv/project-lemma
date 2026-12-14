module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace FourPointSpec

variable {p : ℕ}

noncomputable def ordinarySum [NeZero p] (A B : Finset (ZMod p)) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun s => ∃ a ∈ A, ∃ b ∈ B, a + b = s

noncomputable def restrictedSum [NeZero p] (A B : Finset (ZMod p)) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun s => ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + b = s

def noThreeTermProgression (B : Finset (ZMod p)) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = b + b → a = b

noncomputable def reflections [NeZero p] (B : Finset (ZMod p)) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun s => ∃ b ∈ B, ∃ c ∈ B, b ≠ c ∧ s + c = b + b

def fourPointTopBand : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
    7 ≤ A.card → B.card = 4 → (restrictedSum A B).card = A.card + 2 →
      A.card + 8 ≤ p + 1 → (ordinarySum A B).card ≠ p - 1

def fourPointReflectionBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 17 ≤ p → ∀ (B : Finset (ZMod p)),
    B.card = 4 → noThreeTermProgression B → 8 ≤ (reflections B).card

def sharpAtSeventeen : Prop :=
  let B : Finset (ZMod 17) := {0, 1, 3, 11}
  B.card = 4 ∧ noThreeTermProgression B ∧
    reflections B = {2, 4, 5, 6, 8, 12, 14, 16} ∧ (reflections B).card = 8

end FourPointSpec

theorem FourPoint003Comparator.sharp_reflections :
    FourPointSpec.fourPointReflectionBound ∧ FourPointSpec.sharpAtSeventeen ∧
      FourPointSpec.fourPointTopBand := by sorry
