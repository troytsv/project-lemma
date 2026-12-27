import LimitEntries
import AngleControl

open LatinRectangle LatinFloor LatinGrid Real
namespace LatinLimit

/-- A nonsquare parent. Displayed rows 012 and 120. -/
def tinyPos (i : Fin 2) (x : Fin 3) : Fin 3 := if i = 0 then x else x+2
def tinyRead (i : Fin 2) (j : Fin 3) : Fin 3 := if i = 0 then j else j+1

theorem tiny_laws :
    (∀ i x, tinyRead i (tinyPos i x) = x) ∧ (∀ i j, tinyPos i (tinyRead i j) = j) ∧
    (∀ x i r, tinyPos i x = tinyPos r x → i = r) := by decide

def tiny : Rectangle 2 3 where
  pos i := ⟨tinyPos i,tinyRead i,tiny_laws.1 i,tiny_laws.2.1 i⟩
  distinctColumns x := fun i r h => tiny_laws.2.2 x i r h

theorem tiny_score : imbalance tiny = 4/3 := by
  have h : threeN tiny.pos = 4 := by decide
  have e := three_cast tiny.pos
  rw [h] at e
  change raw tiny.pos = 4/3
  norm_num at e
  linarith only [e]

theorem tiny_upper : value 2 3 ≤ 4/81 := by
  obtain ⟨R,h,he⟩ := minimizer (by decide : 2 ≤ 2) (by decide : 2 ≤ 3)
  rw [← he]
  refine (scaled_mono (h tiny)).trans ?_
  change (imbalance tiny:ℝ)/((3:ℕ):ℝ)^3 ≤ 4/81
  rw [tiny_score]
  norm_num

/-- Even for this nonsquare parent, replacing k/N by k/n in comparison
would give a false conclusion throughout a whole tail of widths. -/
theorem wrong_width (n : ℕ) (hn : 4000000 ≤ n) :
    value 2 3 + 2/(n:ℝ) + (2:ℝ)/(2*√(n:ℝ)) + 12/(n:ℝ) < value 2 n := by
  have hn' : (4000000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have hs : (2000:ℝ) ≤ √(n:ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith only [hn'])
  have hu : (2:ℝ)/(2*√(n:ℝ)) ≤ 1/2000 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*√(n:ℝ))).mpr
    linarith only [hs]
  have h₁ : (2:ℝ)/n ≤ 2/4000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
  have h₂ : (12:ℝ)/n ≤ 12/4000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
  have h₃ : (1:ℝ)/20 < 1/(2*π^2) := by
    rw [show 1/(2*π^2) = 6/π^2/12 by ring]
    linarith only [cutoff_control.1]
  have hf := corrected_floor (by decide : 2 ≤ 2) (by omega : 2 ≤ n)
  rw [Nat.cast_ofNat] at hf
  linarith only [hf,h₃,tiny_upper,h₁,h₂,hu]

end LatinLimit
