module

public import Lemma039.Marginal

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

theorem beta_abs (x : ℝ) : |beta x| ≤ 1/6 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [beta,abs_le]
  constructor
  · nlinarith [sq_nonneg (Int.fract x - 1/2)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1.le)]

theorem kernel_abs (x y : ℝ) : |kernel x y| ≤ 2/3 := by
  rw [kernel_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [beta_abs (x-y),beta_abs (x+y)]

theorem loss_abs (x y : ℝ) : |loss x y| ≤ 2/3 := by
  have ht : |folded x - folded y| ≤ 1 := by
    obtain ⟨hx,hy⟩ := folded_bounds x
    obtain ⟨hu,hv⟩ := folded_bounds y
    rw [abs_le]
    constructor <;> linarith
  rw [loss, origin, abs_le]
  constructor <;> linarith [abs_nonneg (folded x - folded y)]

theorem small_div {p : ℕ} (hp : 5 ≤ p) {x : ℝ} (h : |x| ≤ 2/3) :
    |x/(p:ℝ)| ≤ 1/6 := by
  have ph : (5:ℝ) ≤ p := by exact_mod_cast hp
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ (p:ℝ) from Nat.cast_nonneg p),div_le_iff₀ (by linarith : (0:ℝ)<p)]
  linarith only [ph,h]

theorem width_loss {p : ℕ} (hp : 5 ≤ p) (x y : ℝ) :
    |-(width p / p) * loss x y| ≤ 2/3 := by
  have ph : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hw : width p / p ≤ 1 := by
    rw [width, div_le_iff₀ (by linarith : (0:ℝ)<p)]
    linarith
  rw [abs_mul, abs_neg, abs_of_nonneg
    (div_nonneg (width_pos (by omega : 1 < p)).le (Nat.cast_nonneg _))]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (loss_abs x y)

variable {p : ℕ} [Fact p.Prime]

theorem regular_error (hp : 5 ≤ p) {r : ZMod p} (hr : r ≠ 0) (hne : r ≠ 1)
    (hm : r ≠ -1) (x y : ℝ) :
    |(width p)^2 * (lineMean r (raw x y) - 1/3 - loss x y / width p)| ≤ 2/3 := by
  rw [regular_exact hp hr hne hm]
  exact width_loss hp _ _

theorem square_error (hp : 5 ≤ p) (x y : ℝ) :
    |(width p)^2 * (squareMean (p := p) (raw x y) - 1/3 + margin x y / width p)| ≤ 2 := by
  rw [square_exact hp]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  linarith only [small_div hp (kernel_abs (p*x) (p*y)), width_loss hp (p*x) (p*y),
    kernel_abs x y]

theorem line_error (hp : 5 ≤ p) {r : ZMod p} (hr : r ≠ 0) (hne : r ≠ 1)
    (hm : r ≠ -1) (x y : ℝ) :
    |(width p)^2 * (lineMean r (raw x y) - squareMean (p := p) (raw x y)
      - kernel x y / width p)| ≤ 1 := by
  have w0 := (width_pos (Fact.out : p.Prime).one_lt).ne'
  have h : (width p)^2 * (kernel x y / width p) = width p * kernel x y := by field_simp
  rw [mul_sub, line_exact hr hne hm, h, width,
    show (p:ℝ)*kernel x y - kernel (p*x) (p*y) / p - ((p:ℝ)-1)*kernel x y =
      kernel x y - kernel (p*x) (p*y) / p by ring]
  apply (abs_sub _ _).trans
  linarith only [kernel_abs x y, small_div hp (kernel_abs (p*x) (p*y))]

theorem diagonal_error (hp : 5 ≤ p) (x y : ℝ) :
    |width p * (lineMean (1 : ZMod p) (raw x y) - (1/3 - 2*beta (x-y)))| ≤ 2 := by
  rw [diagonal_exact hp]
  have aux (u v : ℝ) : |loss u v - 2 * beta (u-v)| ≤ 1 := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [loss_abs u v, beta_abs (u-v)]
  apply (abs_add_le _ _).trans
  refine (add_le_add (aux x y) (show |(2 * beta ((p:ℝ)*(x-y)) - loss (p*x) (p*y))/p| ≤ 1 from ?_)).trans (by norm_num)
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ (p:ℝ) from Nat.cast_nonneg p), abs_sub_comm, mul_sub (p:ℝ) x y]
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  exact (div_le_self (abs_nonneg _) h).trans (aux _ _)

end LatinPhase
end
