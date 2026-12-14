module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace SparseSpec

def progressionFree {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ d : G, a+d ∈ S → a+d+d ∈ S → d = 0

def reflected {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) :=
  (S ×ˢ S).image fun q => q.1+q.1-q.2

def sums {p : ℕ} (A B : Finset (ZMod p)) :=
  (A ×ˢ B).image fun q => q.1+q.2

def restricted {p : ℕ} (A B : Finset (ZMod p)) :=
  ((A ×ˢ B).filter fun q => q.1 ≠ q.2).image fun q => q.1+q.2

end SparseSpec

theorem FivePoint004Comparator.sharp_reflections :
    (∀ (p : ℕ) [Fact p.Prime] (B : Finset (ZMod p)), B.card = 5 →
      SparseSpec.progressionFree B →
      (if p = 17 then 16 else 17) ≤ (SparseSpec.reflected B).card) ∧
    (∃ B : Finset (ZMod 17), B.card = 5 ∧ SparseSpec.progressionFree B ∧
      (SparseSpec.reflected B).card = 16) ∧
    (∃ B : Finset (ZMod 19), B.card = 5 ∧ SparseSpec.progressionFree B ∧
      (SparseSpec.reflected B).card = 17) ∧
    (∃ B : Finset (ZMod 23), B.card = 5 ∧ SparseSpec.progressionFree B ∧
      (SparseSpec.reflected B).card = 17) ∧
    (∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), B.card = 5 →
      A.card + 2*B.card ≤ p+1 →
      (SparseSpec.restricted A B).card = A.card+B.card-2 →
      (SparseSpec.sums A B).card ≠ p-1) := by sorry
