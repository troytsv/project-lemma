module

public import Lemma039.LatinQuickBase

@[expose] public section

open Finset LatinGrid
namespace LatinQuick

variable {N d : ℕ} [NeZero N]

/-- Two tails for one bit count, with variance charged to its mean. -/
theorem tail (j : ℕ) (f : Fin N → Fin N → ℕ) (hd : 0 < d)
    (hb : ∀ i u, f i u ≤ 1)
    (ha : avg (fun g : Keys N => (ntotal f g : ℚ)) ≤ (d : ℚ)^2) :
    odds (fun g : Keys N => (d : ℚ)*(20+j) <
      |(ntotal f g : ℚ) - avg (fun a : Keys N => (ntotal f a : ℚ))|) ≤ 2/(2 : ℚ)^j := by
  have hf : ∀ i u, f i u ≤ d := fun i u => (hb i u).trans hd
  have hv : 9*(∑ i, variance (fun u => (f i u : ℚ))) ≤ ((9 : ℕ) : ℚ)*(d : ℚ)^2 := by
    rw [total_mean f] at ha
    have h := sum_le_sum (s := univ) fun i _ => bit_variance (f i) (hb i)
    rw [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (h.trans ha) (by decide)
  let X (g : Keys N) : ℚ := ntotal f g
  let μ := avg X
  let b := (d : ℚ)*(20+j)
  have gap : ((d*(2*(9+1)+j)+0 : ℕ) : ℚ) = b := by
    change ((d*(20+j)+0 : ℕ) : ℚ) = (d : ℚ)*(20+j)
    rw [Nat.add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  let up (g : Keys N) := μ + b ≤ X g
  let down (g : Keys N) := X g + b ≤ μ
  have hu := decay (T := 9) (r := j) (L := 0) (P := up) hd f hf hv
    (Or.inl (by intro g hg; rw [gap]; exact hg))
  have hl := decay (T := 9) (r := j) (L := 0) (P := down) hd f hf hv
    (Or.inr (by intro g hg; rw [gap]; exact hg))
  have cover (g : Keys N) (hg : b < |X g - μ|) : up g ∨ down g := by
    by_contra h
    obtain ⟨h₁,h₂⟩ := not_or.mp h
    have h₃ : X g < μ + b := not_le.mp h₁
    have h₄ : μ < X g + b := not_le.mp h₂
    exact (not_le_of_gt hg) (abs_le.mpr ⟨by linarith only [h₄], by linarith only [h₃]⟩)
  refine (odds_mono cover).trans ((odds_or up down).trans ((add_le_add hu hl).trans ?_))
  simp only [pow_zero, div_one, mul_one]
  rw [← add_div, show (1 : ℚ) + 1 = 2 by norm_num]

end LatinQuick
