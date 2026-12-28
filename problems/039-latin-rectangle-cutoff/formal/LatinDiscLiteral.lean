import LatinDiscUniform

open Finset LatinPhase
noncomputable section
namespace LatinDisc.Literal

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Representatives used for the two physical labels of the single phase. -/
theorem representatives : Transversal ({1,3} : Finset (ZMod 5)) := by
  constructor <;> decide

def vote (u v : ℝ) : ℝ := if u < v then 1 else if u = v then 1/2 else 0

/-- Normalized midpoint among the two observed scores in row r.
For rows 1 and 3 both observations exceed the score at zero. -/
def twoMid (r s : ZMod 5) : ℝ :=
  (vote (score 0 (r*1)) (score 0 s) + vote (score 0 (r*3)) (score 0 s))/2

def X (s : ZMod 5) := twoMid 1 s
def D := LatinDisc.change 0 0 X X

def height (s : ZMod 5) : ℕ := min s.val (5-s.val)
def basic (s : ZMod 5) : ℤ := 8 * (height s : ℤ)
def ranked (s : ZMod 5) : ℤ :=
  if height s = 0 then 0 else if height s = 1 then 5 else 15
def ticks (s t : ZMod 5) : ℤ := |ranked s - ranked t| - |basic s - basic t|

theorem raw_score (s : ZMod 5) : score 0 s = (basic s : ℝ)/20 := by
  have hs := ZMod.val_lt s
  have hf : Int.fract (arg s) = arg s := by
    apply Int.fract_eq_self.mpr
    refine ⟨by unfold arg; positivity, ?_⟩
    rw [arg, div_lt_one (by positivity)]
    exact_mod_cast hs
  rw [score, add_zero, folded, hf, arg, basic, height]
  have hv : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 ∨ s.val = 4 := by omega
  rcases hv with h|h|h|h|h <;> rw [h] <;> norm_num [min_def]

theorem second_row (s : ZMod 5) : twoMid 3 s = X s := by
  have h : score 0 ((3 : ZMod 5)*3) = score 0 (1 : ZMod 5) := by
    rw [raw_score, raw_score, show basic (3*3) = basic 1 by decide]
  simp only [X, twoMid, one_mul, mul_one, h]
  rw [add_comm]

theorem midpoint_score (s : ZMod 5) : X s = (ranked s : ℝ)/20 := by
  have h₁ : basic 1 = 8 := by decide
  have h₃ : basic 3 = 16 := by decide
  have hs : ∀ t : ZMod 5, height t = 0 ∨ height t = 1 ∨ height t = 2 := by decide
  simp only [X, twoMid, one_mul, raw_score, h₁, h₃]
  rcases hs s with h|h|h <;> norm_num [basic, ranked, vote, h]

theorem midpoint_table :
    X 0 = 0 ∧ X 1 = 1/4 ∧ X 2 = 3/4 ∧ X 3 = 3/4 ∧ X 4 = 1/4 := by
  norm_num [midpoint_score, show ranked 0 = 0 by decide, show ranked 1 = 5 by decide,
    show ranked 2 = 15 by decide, show ranked 3 = 15 by decide, show ranked 4 = 5 by decide]

theorem distance_change (s t : ZMod 5) : D s t = (ticks s t : ℝ)/20 := by
  rw [D, LatinDisc.change, raw, midpoint_score, midpoint_score, raw_score, raw_score,
    ← sub_div, ← sub_div, abs_div, abs_div, ← sub_div, abs_of_pos (by norm_num : (0:ℝ) < 20)]
  simp only [ticks, Int.cast_sub, Int.cast_abs]

theorem lift_line (S : Finset (ZMod 5)) (r : ZMod 5) :
    (∑ s ∈ S, D s (r*s)) = ((∑ s ∈ S, ticks s (r*s) : ℤ) : ℝ)/20 := by
  simp only [distance_change, Int.cast_sum, div_eq_mul_inv, sum_mul]

theorem lift_square (S : Finset (ZMod 5)) :
    (∑ s ∈ S, ∑ t ∈ S, D s t) = ((∑ s ∈ S, ∑ t ∈ S, ticks s t : ℤ) : ℝ)/20 := by
  simp only [distance_change, Int.cast_sum, div_eq_mul_inv, sum_mul]

theorem punctured (r : ZMod 5) (hr : r ∈ regular 5) :
    lineMean r D - squareMean D = 1/20 := by
  have h : ∀ u ∈ regular 5, (∑ s ∈ LatinPhase.star 5, ticks s (u*s)) = 8 := by decide
  have q : (∑ s ∈ LatinPhase.star 5, ∑ t ∈ LatinPhase.star 5, ticks s t) = 16 := by decide
  rw [lineMean, squareMean, lineSum, squareSum, lift_line, lift_square, h r hr, q]
  norm_num [width]

theorem slope_three : lineMean 3 D - squareMean D = 1/20 :=
  punctured 3 (by decide)

theorem complete_three : allDiff 3 D = 2/25 := by
  have h : (∑ s : ZMod 5, ticks s (3*s)) = 8 := by decide
  have q : (∑ s : ZMod 5, ∑ t : ZMod 5, ticks s t) = 0 := by decide
  rw [allDiff, lift_line, lift_square, h, q]
  norm_num

theorem axes_matter : lineMean 3 D - squareMean D ≠ allDiff 3 D := by
  rw [slope_three, complete_three]
  norm_num

theorem actual_mean : actualMean D = 1/20 := by
  have h : ∀ r ∈ regular 5, |lineMean r D - squareMean D| = 1/20 := by
    intro r hr
    rw [punctured r hr, abs_of_pos (by norm_num : (0:ℝ) < 1/20)]
  rw [actualMean, sum_congr rfl h, sum_const, regular_card (p := 5) (by decide), nsmul_eq_mul]
  norm_num

end LatinDisc.Literal
end
