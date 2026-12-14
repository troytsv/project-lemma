module

public import Mathlib.Data.ZMod.Basic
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

def integerExpansion : Prop := ∀ X : Finset ℤ, 5 ≤ X.card → progressionFree X →
  3*X.card ≤ (reflected X).card

def modularExpansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Finset (ZMod p)),
  5 ≤ B.card → 6^(B.card-1) < p → progressionFree B → 3*B.card ≤ (reflected B).card

def excludedEndpoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
  5 ≤ B.card → 6^(B.card-1) < p → A.card+2*B.card ≤ p+1 →
  (restricted A B).card = A.card+B.card-2 → (sums A B).card ≠ p-1

end SparseSpec
