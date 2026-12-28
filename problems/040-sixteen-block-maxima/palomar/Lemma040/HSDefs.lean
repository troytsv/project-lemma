module

public import Lemma040.S16Masks

@[expose] public section

/- The full family is always present. Only the counting sets use positivity. -/
namespace Heavy16
open Finset
set_option autoImplicit false
noncomputable section

abbrev Mask := Finset Nat
abbrev Family := Finset Mask
abbrev Weight := Mask → ℝ

def live (A : Family) (v : Weight) : Family := A.filter fun S => 0 < v S
def fours (A : Family) (v : Weight) : Family := (live A v).filter fun S => S.card = 4
def larger (A : Family) (v : Weight) : Family := (live A v).filter fun S => 5 ≤ S.card
def t (A : Family) (v : Weight) : Nat := (fours A v).card
def U (A : Family) (v : Weight) : ℝ := ∑ S ∈ fours A v, v S
def H (A : Family) (v : Weight) : ℝ := ∑ S ∈ larger A v, v S
def P (A : Family) (v : Weight) : ℝ :=
  ∑ S ∈ larger A v, ((S.card : ℝ)-5)*v S

/-- The finite price allowance is an integer, used only for t at most 16. -/
def L (n : Nat) := min 420 (996-57*n)

structure Scaled (A : Family) (w v : Weight) : Prop where
  sub : ∀ S ∈ A, S ⊆ range 16
  meet : ∀ S ∈ A, ∀ T ∈ A, (S ∩ T).Nonempty
  nonneg : ∀ S ∈ A, 0 ≤ v S
  cap : ∀ i ∈ range 16, (∑ S ∈ A, if i ∈ S then v S else 0) ≤ 36
  total : (∑ S ∈ A, v S) = 123
  zeros : ∀ S ∈ A, w S = 0 → v S = 0
  sparse : (live A v).card ≤ 16

structure Bounds (A : Family) (v : Weight) : Prop where
  size : ∀ S ∈ A, 4 ≤ S.card
  weight : ∀ S ∈ A, S.card = 4 → v S ≤ 7
  total : U A v + H A v = 123
  cost : 0 ≤ P A v
  incidence : 39 + P A v ≤ U A v
  count : 4*H A v ≤ 57*(16-(t A v : ℝ)) + P A v
  high : 57*(t A v : ℝ) - 381 ≤ 5*U A v
  budget : 5*H A v ≤ (L (t A v) : ℝ)
  low : 6 ≤ t A v
  top : t A v ≤ 16

structure Top (A : Family) (v : Weight) (F : Family) (x : ℝ) : Prop where
  selected : F ⊆ fours A v
  six : F.card = 6
  attained : ∃ S ∈ F, v S = x
  inside : ∀ S ∈ F, x ≤ v S
  outside : ∀ S ∈ fours A v, S ∉ F → v S ≤ x

def contact (S T : Mask) : ℝ := ((S ∩ T).card : ℝ) - 1

/-- Separate statement for transporting just the prefix to a representative.
It includes the diagonal and the exact count-dependent inequality. -/
structure Six (F : Family) (v : Weight) (x : ℝ) (n : Nat) : Prop where
  six : F.card = 6
  sub : ∀ S ∈ F, S ⊆ range 16
  meet : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty
  four : ∀ S ∈ F, S.card = 4
  pos : 0 < x
  attained : ∃ S ∈ F, v S = x
  weights : ∀ S ∈ F, x ≤ v S ∧ v S ≤ 7
  diag : ∀ S ∈ F, contact S S = 3
  matrix : ∀ S ∈ F, (∑ T ∈ F, contact S T * v T) ≤ 21
  count : 6 ≤ n ∧ n ≤ 16
  exact_bound : max 39 ((57*(n:ℝ)-381)/5) ≤ (∑ S ∈ F, v S) + ((n-6:Nat):ℝ)*x
  uniform : 39 ≤ (∑ S ∈ F, v S) + 4*x

structure Selected (A : Family) (v : Weight) (F : Family) (x : ℝ) : Prop where
  small : ∀ S ∈ A, S.card = 4 → S ∉ F → v S ≤ x
  tail : U A v ≤ (∑ S ∈ F, v S) + ((t A v-6:Nat):ℝ)*x
  test : Six F v x (t A v)

end
end Heavy16
