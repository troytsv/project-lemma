module

public import Lemma039.LatinBTShift

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {m : ℕ} [NeZero m]

/-- A translation in each coordinate of the two linear forms.
    This is pointwise in both extra real arguments. -/
theorem two_moves (b c : H m) (x y : ℝ) :
    (ord (det b c) : ℝ)^2 * (∑ v : H m, saw (theta b v+x) * saw (theta c v+y)) =
      ∑ v : H m, saw (ord (det b c)*(theta b v+x)) * saw (ord (det b c)*(theta c v+y)) := by
  let a := ord (det b c)
  obtain ⟨u,w,hu,hz,hw,ht⟩ := det_moves b c
  have ha := ord_pos (det b c)
  have hm := ord_mul (det b c)
  have first := one_move hu hz hm ha x (fun z => saw (z+y))
  have second := one_move ht hw hm ha y (fun z => saw (a*(z+x)))
  rw [sq, mul_assoc, first]
  calc
    _ = (a:ℝ) * (∑ v : H m, saw (theta c v+y) * saw (a*(theta b v+x))) := by
      exact congrArg ((a:ℝ) * ·) (sum_congr rfl fun _ _ => mul_comm _ _)
    _ = _ := second.trans (sum_congr rfl fun _ _ => mul_comm _ _)

def phases (b c : H m) (x y : ℝ) :=
  ∑ v : H m, saw (theta b v+x) * saw (theta c v+y)

/-- The field coordinate is entirely unrestricted for this identity. -/
def corr {p : ℕ} [NeZero p] (b c : H m) (j l : ZMod p) : ℝ :=
  (∑ s : ZMod p, phases b c (arg (j*s)) (arg (l*s))) / p / (m:ℝ)^2

theorem translation {p : ℕ} [NeZero p] (b c : H m) (j l : ZMod p) :
    corr b c j l =
      ((∑ v : H m, (∑ s : ZMod p,
          saw (addOrderOf (det b c) * (theta b v + arg (j*s))) *
          saw (addOrderOf (det b c) * (theta c v + arg (l*s)))) / (p:ℝ)) / (m:ℝ)^2)
        / (addOrderOf (det b c):ℝ)^2 := by
  rw [← ord_additive]
  have ha : 0 < (ord (det b c) : ℝ) := by exact_mod_cast ord_pos (det b c)
  rw [eq_div_iff (by positivity), mul_comm, corr, ← mul_div_assoc, ← mul_div_assoc,
    mul_sum]
  simp only [phases, two_moves]
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

end LatinBetween
end
