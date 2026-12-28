module

public import Lemma040.HSDefs

@[expose] public section

/- Label costs are actual sums over the original finite sets.
All comparisons of prices are in Nat. The masses and charges are real. -/
namespace Heavy16.Price
open Finset
set_option autoImplicit false
noncomputable section

abbrev Rates := Nat → Nat
def cost (p : Rates) (S : Mask) : Nat := ∑ i ∈ S, p i
def spend (p : Rates) : Nat := ∑ i ∈ range 16, p i
def charge (A : Family) (v : Weight) (p : Rates) : ℝ :=
  ∑ S ∈ A, v S * (cost p S : ℝ)

/-- Data needed for an upper bound on charge. No sparsity or optimality. -/
structure Physical (A : Family) (v : Weight) : Prop where
  sub : ∀ S ∈ A, S ⊆ range 16
  nonneg : ∀ S ∈ A, 0 ≤ v S
  cap : ∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then v S else 0) ≤ 36
  total : (∑ S ∈ A, v S) = 123

/-- Credit is a single sum over distinct positive outside fours.
The rank computation used to certify it is a separate question. -/
structure Low (A F : Family) (v : Weight) (p : Rates) (d ell : Nat) : Prop where
  listed : ∀ S ∈ F, d ≤ cost p S
  paid : ∀ S ∈ larger A v, d ≤ cost p S + ell
  credit : 6*d + (∑ S ∈ fours A v \ F, (d - cost p S)) ≤ ∑ S ∈ F, cost p S
  strict : 180*spend p + 420*ell < 615*d

/-- No positivity assumption on the eleven chosen rows. -/
structure Eleven (A J : Family) (v : Weight) : Prop where
  sub : J ⊆ A
  count : J.card = 11
  four : ∀ S ∈ J, S.card = 4
  mass : 246 ≤ 5 * (∑ S ∈ J, v S)

/-- Only relative ordering across the cut matters. Both sides may tie at zero. -/
structure Head (J F : Family) (v : Weight) : Prop where
  sub : F ⊆ J
  nonempty : F.Nonempty
  order : ∀ S ∈ F, ∀ T ∈ J \ F, v T ≤ v S

structure High (A F : Family) (v : Weight) (p : Rates) (b g : Nat) : Prop where
  base : ∀ S ∈ live A v, b ≤ cost p S
  gain : ∀ S ∈ F, b + g ≤ cost p S
  credit : F.card*b + 11*g ≤ ∑ S ∈ F, cost p S
  strict : 1440*spend p < 4920*b + 1968*g

/-- A consumer supplies this implication on the actual family.
No coverage of eleven-sets is assumed by the price lemmas. -/
def Closed (A : Family) (v : Weight) : Prop :=
  ∀ J, Eleven A J v → ∃ F p b g, Head J F v ∧ High A F v p b g

end
end Heavy16.Price
