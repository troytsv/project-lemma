module

public import Lemma039.SumStar

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc

private theorem axes_triangle {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) :
    |a - b| ≤ x + y := by
  have h := abs_sub_le a 0 b
  rw [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add ha hb)

variable {p : ℕ} [Fact p.Prime]

def allDiff (r : ZMod p) (D : ZMod p → ZMod p → ℝ) : ℝ :=
  (∑ s : ZMod p, D s (r*s))/(p:ℝ) - (∑ s : ZMod p, ∑ t : ZMod p, D s t)/(p:ℝ)/(p:ℝ)

private def axesStar (f : ZMod p → ℝ) : ℝ :=
  (∑ s ∈ LatinPhase.star p, f s) / LatinPhase.width p

private def axesFull (f : ZMod p → ℝ) : ℝ :=
  (∑ s : ZMod p, f s) / (p:ℝ)

private theorem axes_star_bound (f : ZMod p → ℝ) {M : ℝ} (hf : ∀ s, |f s| ≤ M) :
    |axesStar f| ≤ M := by
  have hw := LatinPhase.width_pos (Fact.out : p.Prime).one_lt
  rw [axesStar, abs_div, abs_of_pos hw, div_le_iff₀ hw, mul_comm M, ← LatinPhase.star_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => hf s)

private theorem axes_full_bound (f : ZMod p → ℝ) {M : ℝ} (hf : ∀ s, |f s| ≤ M) :
    |axesFull f| ≤ M := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [axesFull, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ ∑ _s : ZMod p, M := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => hf s)
    _ = M * (p:ℝ) := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

private theorem axes_erase (f : ZMod p → ℝ) {M : ℝ} (hf : ∀ s, |f s| ≤ M) :
    |axesStar f - axesFull f| ≤ 2*M/(p:ℝ) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw := LatinPhase.width_pos (Fact.out : p.Prime).one_lt
  have h : axesStar f * LatinPhase.width p = (∑ s : ZMod p, f s) - f 0 := by
    rw [axesStar, div_mul_cancel₀ _ hw.ne', LatinPhase.sum_star]
  have e : axesStar f - axesFull f = (axesStar f - f 0) / (p:ℝ) := by
    rw [eq_div_iff hp.ne', sub_mul, axesFull, div_mul_cancel₀ _ hp.ne']
    rw [LatinPhase.width, mul_sub, mul_one] at h
    linarith only [h]
  rw [e, abs_div, abs_of_pos hp, two_mul]
  exact div_le_div_of_nonneg_right (axes_triangle (axes_star_bound f hf) (hf 0)) hp.le

/-- Erase zero once on the line and once in each coordinate of the square.
The bound uses the size of the change itself, even at the axes. -/
theorem axes_cost (r : ZMod p) (D : ZMod p → ZMod p → ℝ) {M : ℝ}
    (hD : ∀ s t, |D s t| ≤ M) :
    |LatinPhase.lineMean r D - LatinPhase.squareMean D - allDiff r D| ≤ 6*M/(p:ℝ) := by
  have line := axes_erase (fun s => D s (r*s)) (fun s => hD s (r*s))
  have outer := axes_erase (fun s => axesStar (D s)) (fun s => axes_star_bound (D s) (hD s))
  have inner : |axesFull (fun s => axesStar (D s)) - axesFull (fun s => axesFull (D s))|
      ≤ 2*M/(p:ℝ) := by
    have hi := axes_full_bound (fun s => axesStar (D s) - axesFull (D s))
      (fun s => axes_erase (D s) (hD s))
    simpa only [axesFull, sum_sub_distrib, sub_div] using hi
  have square : |LatinPhase.squareMean D -
      (∑ s : ZMod p, ∑ t : ZMod p, D s t)/(p:ℝ)/(p:ℝ)| ≤ 2*M/(p:ℝ) + 2*M/(p:ℝ) := by
    have pull (s : Finset (ZMod p)) (f : ZMod p → ℝ) (b : ℝ) :
        (∑ i ∈ s, f i / b) = (∑ i ∈ s, f i) / b := by
      simp only [div_eq_mul_inv, sum_mul]
    have h := (abs_sub_le _ _ _).trans (add_le_add outer inner)
    simpa only [LatinPhase.squareMean, LatinPhase.squareSum, axesStar, axesFull,
      pull, div_div, sq] using h
  have rearrange (a b c d : ℝ) : a - b - (c - d) = a - c - (b - d) := by ring
  rw [allDiff, rearrange]
  exact (axes_triangle line square).trans_eq (by ring)

end LatinDisc
end
