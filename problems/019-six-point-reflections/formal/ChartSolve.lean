import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ChartSolve

/-- An affine form with integer coefficients `(constant, x coefficient, y coefficient)`. -/
abbrev W := ℤ × ℤ × ℤ
abbrev Form := W

def ev {p : ℕ} (f : W) (x y : ZMod p) : ZMod p :=
  (f.1 : ZMod p) + (f.2.1 : ZMod p) * x + (f.2.2 : ZMod p) * y

def det (f g : W) : ℤ := f.2.1 * g.2.2 - f.2.2 * g.2.1

def numeratorX (f g : W) : ℤ := f.2.2 * g.1 - f.1 * g.2.2

def numeratorY (f g : W) : ℤ := f.1 * g.2.1 - f.2.1 * g.1

/-- An integer of absolute value at most 27 cannot vanish at a larger modulus. -/
theorem intCast_ne_zero_of_natAbs_le_27 {p : ℕ} (hp : 27 < p) {d : ℤ}
    (hd : d ≠ 0) (hb : d.natAbs ≤ 27) : (d : ZMod p) ≠ 0 := by
  intro h
  have hdiv : (p : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h
  have hnat : p ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv)
  exact (Nat.not_le_of_gt hp) ((Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hnat).trans hb)

theorem det_cast_ne_zero {p : ℕ} (hp : 27 < p) {f g : W}
    (hd : det f g ≠ 0) (hb : (det f g).natAbs ≤ 27) : (det f g : ZMod p) ≠ 0 :=
  intCast_ne_zero_of_natAbs_le_27 hp hd hb

section Prime

variable {p : ℕ} [Fact p.Prime]

theorem reconstruct_of_det_ne_zero {f g : W} {x y : ZMod p}
    (hd : (det f g : ZMod p) ≠ 0) (hf : ev f x y = 0) (hg : ev g x y = 0) :
    x = (numeratorX f g : ZMod p) / (det f g : ZMod p) ∧
    y = (numeratorY f g : ZMod p) / (det f g : ZMod p) := by
  simp only [ev] at hf hg
  constructor
  · apply (eq_div_iff hd).2
    simp only [det, numeratorX, Int.cast_sub, Int.cast_mul]
    linear_combination (g.2.2 : ZMod p) * hf - (f.2.2 : ZMod p) * hg
  · apply (eq_div_iff hd).2
    simp only [det, numeratorY, Int.cast_sub, Int.cast_mul]
    linear_combination (f.2.1 : ZMod p) * hg - (g.2.1 : ZMod p) * hf

theorem reconstruct {f g : W} {x y : ZMod p} (hp : 27 < p)
    (hd : det f g ≠ 0) (hb : (det f g).natAbs ≤ 27)
    (hf : ev f x y = 0) (hg : ev g x y = 0) :
    x = (numeratorX f g : ZMod p) / (det f g : ZMod p) ∧
    y = (numeratorY f g : ZMod p) / (det f g : ZMod p) :=
  reconstruct_of_det_ne_zero (det_cast_ne_zero hp hd hb) hf hg

theorem ev_at_reconstruction {f g : W} (hd : (det f g : ZMod p) ≠ 0) :
    let x := (numeratorX f g : ZMod p) / (det f g : ZMod p)
    let y := (numeratorY f g : ZMod p) / (det f g : ZMod p)
    ev f x y = 0 ∧ ev g x y = 0 := by
  dsimp only
  constructor <;> unfold ev <;> field_simp [hd] <;>
    simp only [det, numeratorX, numeratorY, Int.cast_sub, Int.cast_mul] <;> ring

end Prime

end ChartSolve
