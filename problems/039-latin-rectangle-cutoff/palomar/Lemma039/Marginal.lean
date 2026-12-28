module

public import Lemma039.RawLines

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

def margin (x y : ℝ) := ell (folded x) + ell (folded y) - 2/3
def loss (x y : ℝ) := 1/3 - origin x y

theorem kernel_split (x y : ℝ) : kernel x y = margin x y + loss x y := by
  unfold kernel margin loss
  ring

theorem margin_beta (x y : ℝ) : margin x y = beta (2*x) + beta (2*y) := by
  rw [margin,ell_folded,ell_folded]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem two_ne (hp : 5 ≤ p) : (2: ZMod p) ≠ 0 := by
  intro h
  apply one_ne_neg_one hp
  rw [← add_eq_zero_iff_eq_neg]
  simpa only [← one_add_one_eq_two] using h

theorem single_sum (hp : 5 ≤ p) (x : ℝ) :
    ∑ s ∈ LatinPhase.star p, single x s = beta (2*(p*x))/p - beta (2*x) := by
  have he : single (p := p) x = fun s => wave (2*x) (2*s) := by
    funext s
    rw [single,wave,← ((Period.refl (2*x)).add (arg_twice s)).beta_eq]
    congr 1
    ring
  rw [he, sum_mul_star (two_ne hp) (wave _), sum_star, wave_sum, wave_zero, mul_left_comm]

theorem raw_square_sum (hp : 5 ≤ p) (x y : ℝ) :
    squareSum (p := p) (raw x y) =
      (width p)^2/3 + width p * (margin (p*x) (p*y)/p - margin x y) -
        ((width p-1) * (kernel (p*x) (p*y)/p) + kernel x y) := by
  rw [raw_decomp]
  have ha (f g : ZMod p → ZMod p → ℝ) :
      squareSum (fun s t => f s t + g s t) = squareSum f + squareSum g := by
    simp only [squareSum,sum_add_distrib]
  have hb (f g : ZMod p → ZMod p → ℝ) :
      squareSum (fun s t => f s t - 2 * g s t) = squareSum f - 2 * squareSum g := by
    simp only [squareSum,sum_sub_distrib,← mul_sum]
  rw [hb,ha,ha,ha,cross_minus,cross_plus,wave_sum,wave_sum,wave_zero,wave_zero]
  simp only [squareSum,star_const,← mul_sum,single_sum hp]
  rw [margin_beta, margin_beta, kernel_eq, kernel_eq, ← mul_sub (p:ℝ) x y,
    ← mul_add (p:ℝ) x y]
  ring

/-- Exact two-variable correction after the two axes have been deleted. -/
theorem square_exact (hp : 5 ≤ p) (x y : ℝ) :
    (width p)^2 * (squareMean (p := p) (raw x y) - 1/3 + margin x y / width p) =
      -(width p / p) * loss (p*x) (p*y) + kernel (p*x) (p*y) / p - kernel x y := by
  have hn := (width_pos (Fact.out : p.Prime).one_lt).ne'
  rw [squareMean, raw_square_sum hp, kernel_split (p*x)]
  field_simp
  ring

theorem regular_exact (hp : 5 ≤ p) {r : ZMod p} (hr : r ≠ 0) (hne : r ≠ 1)
    (hm : r ≠ -1) (x y : ℝ) :
    (width p)^2 * (lineMean r (raw x y) - 1/3 - loss x y / width p) =
      -(width p / p) * loss (p*x) (p*y) := by
  have h := line_exact hr hne hm x y
  have g := square_exact hp x y
  have hw := (width_pos (Fact.out : p.Prime).one_lt).ne'
  have kg : p * kernel x y - kernel x y = width p * (margin x y + loss x y) := by
    rw [width, kernel_split]
    ring
  have hd : (width p)^2 * (margin x y / width p + loss x y / width p) =
      width p * (margin x y + loss x y) := by field_simp
  linarith only [h,g,kg,hd]

theorem diagonal_exact (hp : 5 ≤ p) (x y : ℝ) :
    width p * (lineMean (1 : ZMod p) (raw x y) - (1/3 - 2*beta (x-y))) =
      loss x y - 2*beta (x-y) + (2*beta (p*(x-y)) - loss (p*x) (p*y))/p := by
  have h := same_base_exact hp x y
  have g := square_exact hp x y
  have hw := (width_pos (Fact.out : p.Prime).one_lt).ne'
  apply mul_left_cancel₀ hw
  have kg : p * kernel x y - kernel x y = width p * (margin x y + loss x y) := by
    rw [width, kernel_split]
    ring
  have hd : (width p)^2 * (margin x y / width p) = width p * margin x y := by field_simp
  have he : width p * (p*beta (x-y)) =
      (width p)^2*beta (x-y) + width p * beta (x-y) := by rw [width]; ring
  simp only [div_eq_mul_inv] at h g hd ⊢
  linarith only [h,g,kg,hd,he]

end LatinPhase
end
