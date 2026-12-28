module

public import Lemma039.RateBudget
public import Lemma039.RateTies
public import Lemma039.RatePrice
public import Lemma039.Estimate

@[expose] public section

open Finset LatinPhase LatinCalibration LatinRectangle
noncomputable section
namespace LatinBridge

/-- The stated tie and fluctuation charges, in units of the unordered raw sum. -/
def drawing (E : Type) [Fintype E] (k n : ℕ) : ℝ :=
  (k:ℝ)*n*(Fintype.card E:ℝ)^2/2 +
    2*spread E*Real.sqrt k*(n.choose 2:ℝ)

variable {E : Type} [Fintype E] {k n s p : ℕ} {δ : ℝ}

theorem drawing_price [Nonempty E] (g : Ready E p n s δ) (hk : k ≤ n) (hd : 0 < δ) :
    drawing E k n / (n:ℝ)^3 ≤ δ/3 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) g.lower
  have hs := g.pos
  let q := 2 * Fintype.card E
  let a := 262144 * (q:ℝ)^2
  have hv : (s:ℝ)^4 ≤ 16*(n:ℝ) := by exact_mod_cast g.compare
  have hw : (LatinGrid.width q s:ℝ) = a*s := by unfold LatinGrid.width a; push_cast; rfl
  have hy : 512*a ≤ δ*s := g.cheap
  refine (div_le_div_of_nonneg_right (draw_envelope E hk hs g.upper g.margin) (by positivity)).trans ?_
  rw [hw, div_le_iff₀ (by positivity)]
  have hstep : 4*(s:ℝ)^2*(a*s) ≤ δ/3*n := by
    have hv' := mul_le_mul_of_nonneg_left hv hd.le
    have hy' := mul_le_mul_of_nonneg_right hy (show 0 ≤ (s:ℝ)^3 by positivity)
    linarith only [hv',hy',show 0 ≤ δ*n by positivity]
  linarith only [mul_le_mul_of_nonneg_left hstep (sq_nonneg (n:ℝ))]

end LatinBridge
end
