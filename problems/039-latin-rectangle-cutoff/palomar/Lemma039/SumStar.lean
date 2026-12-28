module

public import Lemma039.Signs
public import Lemma039.Angles
public import Lemma039.Distribution

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

def width (p : ℕ) : ℝ := (p:ℝ) - 1

theorem width_nat (p : ℕ) [NeZero p] : width p = ((p-1:ℕ):ℝ) := by
  have hp : 1 ≤ p := NeZero.pos p
  rw [width, Nat.cast_sub hp, Nat.cast_one]

theorem width_pos {p : ℕ} (hp : 1 < p) : 0 < width p := by
  rw [width]
  exact sub_pos.mpr (by exact_mod_cast hp)

variable {p : ℕ}

theorem beta_mod (p : ℕ) [NeZero p] (x : ℝ) :
    ∑ s : ZMod p, beta (x + arg s) = beta (p*x)/p := by
  rw [← beta_grid (NeZero.pos p) x]
  apply sum_bij' (fun (s : ZMod p) _ => s.val) (fun (j : ℕ) _ => (j : ZMod p))
  · exact fun s _ => mem_range.mpr (ZMod.val_lt s)
  · exact fun _ _ => mem_univ _
  · exact fun s _ => ZMod.natCast_zmod_val s
  · exact fun j hj => (ZMod.val_natCast p j).trans (Nat.mod_eq_of_lt (mem_range.mp hj))
  · exact fun _ _ => rfl

section Base
variable [NeZero p]

theorem sum_star {R : Type*} [AddCommGroup R] (f : ZMod p → R) :
    ∑ s ∈ LatinPhase.star p, f s = (∑ s : ZMod p, f s) - f 0 :=
  eq_sub_of_add_eq (sum_erase_add _ f (mem_univ _))

theorem star_const (p : ℕ) [NeZero p] (x : ℝ) :
    ∑ _ ∈ LatinPhase.star p, x = width p*x := by
  rw [sum_const, nsmul_eq_mul, card_star, width_nat]

def lineSum (r : ZMod p) (D : ZMod p → ZMod p → ℝ) :=
  ∑ s ∈ LatinPhase.star p, D s (r*s)
def squareSum (D : ZMod p → ZMod p → ℝ) :=
  ∑ s ∈ LatinPhase.star p, ∑ t ∈ LatinPhase.star p, D s t
def lineMean (r : ZMod p) (D : ZMod p → ZMod p → ℝ) := lineSum r D / width p
def squareMean (D : ZMod p → ZMod p → ℝ) := squareSum D / (width p)^2
def excess (r : ZMod p) (D : ZMod p → ZMod p → ℝ) :=
  width p * lineSum r D - squareSum D

theorem mean_diff (hp : 1 < p) (r : ZMod p) (D : ZMod p → ZMod p → ℝ) :
    (width p)^2*(lineMean r D - squareMean D) = excess r D := by
  have hn := (width_pos hp).ne'
  rw [lineMean, squareMean, excess]
  field_simp

theorem excess_add (r : ZMod p) (D E : ZMod p → ZMod p → ℝ) :
    excess r (fun s t => D s t + E s t) = excess r D + excess r E := by
  simp only [excess, lineSum, squareSum, sum_add_distrib]
  ring

theorem excess_sub (r : ZMod p) (D E : ZMod p → ZMod p → ℝ) :
    excess r (fun s t => D s t - E s t) = excess r D - excess r E := by
  simp only [excess, lineSum, squareSum, sum_sub_distrib]
  ring

theorem excess_mul (r : ZMod p) (k : ℝ) (D : ZMod p → ZMod p → ℝ) :
    excess r (fun s t => k * D s t) = k * excess r D := by
  simp only [excess, lineSum, squareSum, ← mul_sum]
  ring

theorem excess_fst (r : ZMod p) (f : ZMod p → ℝ) :
    excess r (fun s _ => f s) = 0 := by
  simp only [excess, lineSum, squareSum, star_const, ← mul_sum, sub_self]

theorem cross_plus (f : ZMod p → ℝ) :
    squareSum (fun s t => f (s+t)) =
    (width p - 1) * (∑ s : ZMod p, f s) + f 0 := by
  have hs (s : ZMod p) :
      ∑ t ∈ LatinPhase.star p, f (s+t) = (∑ t : ZMod p, f t) - f s := by
    rw [sum_star, add_zero]
    exact congrArg (· - f s) (Equiv.sum_comp (Equiv.addLeft s) f)
  simp only [squareSum, hs, sum_sub_distrib, star_const]
  rw [sum_star f]
  ring

theorem cross_minus (f : ZMod p → ℝ) :
    squareSum (fun s t => f (s-t)) =
    (width p - 1) * (∑ s : ZMod p, f s) + f 0 := by
  have hs (s : ZMod p) :
      ∑ t ∈ LatinPhase.star p, f (s-t) = (∑ t : ZMod p, f t) - f s := by
    rw [sum_star, sub_zero]
    exact congrArg (· - f s) (Equiv.sum_comp (Equiv.subLeft s) f)
  simp only [squareSum, hs, sum_sub_distrib, star_const]
  rw [sum_star f]
  ring

end Base

section Prime
variable [Fact p.Prime]

theorem sum_mul_star {r : ZMod p} (hr : r ≠ 0) (f : ZMod p → ℝ) :
    ∑ s ∈ LatinPhase.star p, f (r*s) = ∑ s ∈ LatinPhase.star p, f s := by
  simpa only [mul_comm r] using sum_star_mul hr f

theorem excess_snd {r : ZMod p} (hr : r ≠ 0) (f : ZMod p → ℝ) :
    excess r (fun _ t => f t) = 0 := by
  rw [excess, lineSum, squareSum, sum_mul_star hr f, star_const, sub_self]

theorem excess_plus {r : ZMod p} (hr : r ≠ -1) (f : ZMod p → ℝ) :
    excess r (fun s t => f (s+t)) = (∑ s : ZMod p, f s) - p*f 0 := by
  have h : 1 + r ≠ 0 := by rw [add_comm]; exact mt add_eq_zero_iff_eq_neg.mp hr
  rw [excess, cross_plus, lineSum]
  conv_lhs =>
    arg 1
    arg 2
    arg 2
    ext s
    rw [show s + r*s = (1+r)*s by ring]
  rw [sum_mul_star h f, sum_star f, width]
  ring

theorem excess_minus {r : ZMod p} (hr : r ≠ 1) (f : ZMod p → ℝ) :
    excess r (fun s t => f (s-t)) = (∑ s : ZMod p, f s) - p*f 0 := by
  have h := sub_ne_zero.mpr hr.symm
  rw [excess, cross_minus, lineSum]
  conv_lhs =>
    arg 1
    arg 2
    arg 2
    ext s
    rw [show s - r*s = (1-r)*s by ring]
  rw [sum_mul_star h f, sum_star f, width]
  ring

theorem excess_one (f : ZMod p → ℝ) :
    excess 1 (fun s t => f (s-t)) =
    ((∑ s : ZMod p, f s) - p*f 0) + width p * (p*f 0 - ∑ s : ZMod p, f s) := by
  rw [excess, cross_minus, lineSum]
  simp only [one_mul, sub_self, star_const, width]
  ring

end Prime
end LatinPhase
end
