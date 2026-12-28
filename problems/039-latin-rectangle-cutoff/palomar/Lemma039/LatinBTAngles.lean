module

public import Lemma039.LatinBTGram
public import Lemma039.LatinPhaseAverage

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

theorem fract_congr {x y : ℝ} (h : Period x y) : Int.fract x = Int.fract y := by
  obtain ⟨z,rfl⟩ := h
  rw [Int.fract_add_intCast]

variable {m p : ℕ} [NeZero m] [Fact p.Prime]

def angle (r X : G m p) := theta r.1 X.1 + arg (r.2 * X.2)

theorem angle_add (r X Y : G m p) :
    Period (angle r X + angle r Y) (angle r (X+Y)) := by
  rw [angle, angle, angle, Prod.fst_add, Prod.snd_add, mul_add, add_add_add_comm]
  exact (theta_add _ _ _).add (arg_add _ _)

theorem angle_sub (r X Y : G m p) :
    Period (angle r X - angle r Y) (angle r (X-Y)) := by
  rw [angle, angle, angle, Prod.fst_sub, Prod.snd_sub, mul_sub, add_sub_add_comm]
  exact (theta_sub _ _ _).add (arg_sub _ _)

theorem modulus_unit (hp : m < p) : (m:ZMod p) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp, ZMod.val_zero] at this
  exact NeZero.ne m this

/-- No phase shift of denominator m can cancel a nonzero field coordinate. -/
theorem no_jump (hp : m < p) (a : ZMod m) {s : ZMod p} (hs : s ≠ 0) :
    Int.fract (arg a + arg s) ≠ 0 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro hz
  have he := Int.fract_add_floor (arg a + arg s)
  rw [hz,zero_add] at he
  have hh : Period (arg ((m:ZMod p)*s)) 0 := by
    apply (arg_scale m s).symm.trans
    refine ⟨(m:ℤ)*⌊arg a + arg s⌋ - a.val, ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, he, zero_add, mul_add,
      show (m:ℝ)*arg a = a.val from mul_div_cancel₀ _ hm.ne']
    ring
  let z := (m:ZMod p)*s
  have hv : 0 < z.val := Nat.pos_of_ne_zero (by
    intro e
    exact mul_ne_zero (modulus_unit hp) hs (ZMod.val_injective p (e.trans ZMod.val_zero.symm)))
  have hlt : arg z < 1 := (div_lt_one hp').mpr (by exact_mod_cast ZMod.val_lt z)
  have hgt : 0 < arg z := div_pos (by exact_mod_cast hv) hp'
  have e := fract_congr hh
  rw [Int.fract_eq_self.mpr ⟨hgt.le,hlt⟩,Int.fract_zero] at e
  exact hgt.ne' e

theorem angle_good (hp : m < p) {r X : G m p} (hr : r ∈ gridRows m p) (hx : X.2 ≠ 0) :
    Int.fract (angle r X) ≠ 0 :=
  no_jump hp (dot r.1 X.1) (mul_ne_zero (mem_star.mp (mem_product.mp hr).2) hx)

theorem twice_good (hp : m < p) (h5 : 5 ≤ p) {r W : G m p} (hr : r ∈ gridRows m p)
    (hw : W.2 ≠ 0) : Int.fract (angle r W + angle r W) ≠ 0 := by
  rw [fract_congr (angle_add _ _ _)]
  exact angle_good hp hr (by
    rw [Prod.snd_add, ← two_mul]
    exact mul_ne_zero (two_ne h5) hw)

end LatinBetween
end
