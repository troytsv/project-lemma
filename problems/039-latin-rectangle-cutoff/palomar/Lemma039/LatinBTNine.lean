module

public import Lemma039.LatinBTBasic

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

private theorem square3 (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

private theorem square9 (d a b c e i j k l : ℝ) :
    ((d-a-b-c-e+i+j+k+l)/2)^2 ≤
      3*(d^2+a^2+b^2+c^2+e^2+i^2+j^2+k^2+l^2) := by
  have h := square3 (d + -a + -b) (-c + -e + i) (j+k+l)
  linarith only [h, square3 d (-a) (-b), square3 (-c) (-e) i, square3 j k l,
    sq_nonneg (d-a-b-c-e+i+j+k+l)]

variable {m p : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}

theorem basic_identity (hp : m < p) (h5 : 5 ≤ p) (hT : Transversal T)
    (U V W : G m p) (hw : W.2 ≠ 0) :
    1 - 2*basic T U V W =
      prodMean (W+W) (W+W) -
      prodMean (W+W) (W+U) - prodMean (W+W) (W-U) -
      prodMean (W+W) (W+V) - prodMean (W+W) (W-V) +
      prodMean (W+U) (W+V) + prodMean (W+U) (W-V) +
      prodMean (W-U) (W+V) + prodMean (W-U) (W-V) := by
  have hb : 0 < (B m:ℝ) := by exact_mod_cast B_pos (NeZero.pos m)
  have hpos := width_pos (Fact.out : p.Prime).one_lt
  have hone : (1:ℝ) = (∑ _ ∈ gridRows m p, (1:ℝ)) / ((B m:ℝ)*width p) := by
    rw [sum_const,nsmul_eq_mul,mul_one,card_gridRows,div_self (by positivity)]
  rw [basic_expand hT,hone,← mul_div_assoc, mul_sum]
  simp only [prodMean, ← sub_div, ← add_div, ← sum_sub_distrib, ← sum_add_distrib]
  apply congrArg (· / ((B m:ℝ)*width p))
  refine sum_congr rfl fun r hr => ?_
  rw [raw_point hp h5 U V W hw hr]
  ring

theorem basic_square (hp : m < p) (h5 : 5 ≤ p) (hT : Transversal T)
    (U V W : G m p) (hw : W.2 ≠ 0) :
    (basic T U V W - 1/3)^2 ≤
      3*(1/(p:ℝ)^2 +
      (prodMean (W+W) (W+U))^2 + (prodMean (W+W) (W-U))^2 +
      (prodMean (W+W) (W+V))^2 + (prodMean (W+W) (W-V))^2 +
      (prodMean (W+U) (W+V))^2 + (prodMean (W+U) (W-V))^2 +
      (prodMean (W-U) (W+V))^2 + (prodMean (W-U) (W-V))^2) := by
  have hs := square9 (prodMean (W+W) (W+W)-1/3)
    (prodMean (W+W) (W+U)) (prodMean (W+W) (W-U))
    (prodMean (W+W) (W+V)) (prodMean (W+W) (W-V))
    (prodMean (W+U) (W+V)) (prodMean (W+U) (W-V))
    (prodMean (W-U) (W+V)) (prodMean (W-U) (W-V))
  have hd := diagonal_small hp (X := W+W)
    (by rw [Prod.snd_add,← two_mul]; exact mul_ne_zero (two_ne h5) hw)
  refine le_trans ?_ (hs.trans ?_)
  · refine le_of_eq ?_
    rw [← neg_sq (basic T U V W - 1/3)]
    exact congrArg (· ^ 2) (by linarith only [basic_identity hp h5 hT U V W hw])
  · linarith only [hd]

end LatinBetween
end
