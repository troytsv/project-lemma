module

public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace BalaPilot
variable {R : Type*} [CommRing R]

def residual (b c X Y : R) (i : ℕ) : R :=
  c * b^i * (1 - Y*X^(i+1)) - b*(b^i-1)*(1-Y*X^i) - b*b^i*(X-1)

private theorem forceUnit [IsLocalRing R] {u v A : R} (ha : A ≠ 0)
    (hz : A * (u + v) = 0) (hv : IsUnit v) : IsUnit u := by
  have h : IsUnit ((u+v) + (-u)) := by simpa using hv
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with hu | hu
  · exact (ha (hu.mul_left_eq_zero.mp hz)).elim
  · simpa using hu.neg

set_option maxHeartbeats 1400000 in
theorem elimination [IsLocalRing R] {b c X Y : R} (hb : IsUnit b) (hc : IsUnit c)
    (hx : IsUnit X) (hy : IsUnit Y)
    (f0 : residual b c X Y 0 = 0) (f1 : residual b c X Y 1 = 0)
    (f2 : residual b c X Y 2 = 0) (f3 : residual b c X Y 3 = 0) :
    (X = 1 ∧ Y = 1) ∨
    (X = -1 ∧ b = -1 ∧ c^2 - 2*c + 2 = 0 ∧ c*(1+Y) = 2) := by
  unfold residual at f0 f1 f2 f3
  by_cases h : X = 1
  · subst X
    left
    refine ⟨rfl, sub_eq_zero.mp (hc.mul_right_eq_zero.mp ?_)⟩
    linear_combination -f0
  have ha := sub_ne_zero.mpr h
  have s : (X-1) * (b*(b-1) + c^2*Y*X) = 0 := by
    apply hb.mul_right_eq_zero.mp
    linear_combination -c*f1 + b*(c-b+1)*f0
  have hu : IsUnit (b-1) :=
    isUnit_of_mul_isUnit_right (forceUnit ha s (((hc.pow 2).mul hy).mul hx))
  have d : (X-1)*(X-b) = 0 := by
    apply (((hb.mul hy).mul hx).mul hu).mul_right_eq_zero.mp
    linear_combination f3 - (1+b+b*X)*f2 + (b+b*X+b^2*X)*f1 - b^2*X*f0
  have ha' : IsUnit (X-1) := by
    apply forceUnit ha (v := -(b-1)) _ hu.neg
    linear_combination d
  have he : X = b := sub_eq_zero.mp (ha'.mul_right_eq_zero.mp d)
  subst X
  have q : b+1 = 0 := by
    apply ((hb.mul hu).mul ha').mul_right_eq_zero.mp
    linear_combination f2 - (b+b^2)*f1 + b^3*f0
  have hm : b = -1 := eq_neg_of_add_eq_zero_left q
  subst b
  have ss := ha'.mul_right_eq_zero.mp s
  right
  refine ⟨rfl, rfl, ?_, ?_⟩
  · linear_combination ss + c*f0
  · linear_combination f0

end BalaPilot
