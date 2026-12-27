module

public import Lemma036.Arc
public import Lemma036.Williams

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]

def fold (x : ZMod m) : ℚ := 2 * ((min x.val (m-x.val) : ℕ) : ℚ)

theorem will_error (x : ZMod m) :
    0 ≤ fold x - will x ∧ fold x - will x ≤ 1 := by
  have hx := x.val_lt
  have e : (2 * min x.val (m-x.val) = will x ∨
      2 * min x.val (m-x.val) = will x + 1) := by
    unfold will
    split <;> omega
  unfold fold
  rcases e with h|h <;>
    have w := congrArg (fun u : ℕ => (u:ℚ)) h <;> push_cast at w ⊢ <;> constructor <;> linarith

theorem arc_neg (x : ZMod m) : arc (-x) = arc x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  rw [arc,arc,ZMod.neg_val,ite_eq_right hx,Nat.cast_sub x.val_le]
  ring

theorem fold_neg (x : ZMod m) : fold (-x) = fold x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  rw [fold,fold,ZMod.neg_val,ite_eq_right hx,Nat.sub_sub_self x.val_le,min_comm]

private theorem arc_add {x y : ZMod m} (h : x.val + y.val ≤ m) :
    arc (x+y) = ((x.val:ℚ) + y.val) * (m - ((x.val:ℚ) + y.val)) := by
  rcases h.lt_or_eq with h|h
  · rw [arc, ZMod.val_add_of_lt h, Nat.cast_add]
  have e : (x.val:ℚ) + y.val = m := by exact_mod_cast h
  rw [arc, ZMod.val_add_of_le h.ge, h, Nat.sub_self, Nat.cast_zero,e,sub_self,mul_zero,zero_mul]

private theorem arc_sub {x y : ZMod m} (h : y.val ≤ x.val) :
    arc (x-y) = ((x.val:ℚ) - y.val) * (m - ((x.val:ℚ) - y.val)) := by
  rw [arc, ZMod.val_sub h, Nat.cast_sub h]

private def law (x y : ZMod m) : Prop :=
  (m:ℚ) * |fold x - fold y| =
    2 * arc (x+y) + 2 * arc (x-y) - arc (x+x) - arc (y+y)

private theorem flip {x y : ZMod m} (h : law x y) : law y x := by
  unfold law at *
  rw [abs_sub_comm, add_comm y x, ← neg_sub x y,arc_neg]
  linarith only [h]

private theorem reflect {x y : ZMod m} (h : law x y) : law (-x) y := by
  unfold law at *
  rw [fold_neg,show -x+y=-(x-y) by ring, show -x-y=-(x+y) by ring,
    show -x + -x = -(x+x) by ring, arc_neg,arc_neg,arc_neg]
  linarith only [h]

private theorem small_law {x y : ZMod m} (hx : 2*x.val ≤ m) (hy : y.val ≤ x.val) :
    law x y := by
  have h : (0:ℚ) ≤ 2 * (x.val:ℚ) - 2*y.val :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) (by norm_num))
  unfold law fold
  rw [min_eq_left (show x.val ≤ m-x.val by omega),
      min_eq_left (show y.val ≤ m-y.val by omega), abs_of_nonneg h,
      arc_add (x:=x) (y:=y) (by omega), arc_sub hy,
      arc_add (x:=x) (y:=x) (by omega), arc_add (x:=y) (y:=y) (by omega)]
  ring

private theorem half_law {x y : ZMod m} (hx : 2*x.val ≤ m) (hy : 2*y.val ≤ m) :
    law x y := by
  rcases le_total y.val x.val with h | h
  · exact small_law hx h
  · exact flip (small_law hy h)

private theorem side {x : ZMod m} (h : ¬ 2*x.val ≤ m) : 2*(-x).val ≤ m := by
  rw [ZMod.neg_val]
  split <;> omega

private theorem one_side {x : ZMod m} (hx : 2*x.val ≤ m) (y : ZMod m) : law x y := by
  by_cases hy : 2*y.val ≤ m
  · exact half_law hx hy
  have h := reflect (half_law (side hy) hx)
  rw [neg_neg] at h
  exact flip h

theorem folded_identity (x y : ZMod m) : (m:ℚ) * |fold x - fold y| =
    2 * arc (x+y) + 2 * arc (x-y) - arc (x+x) - arc (y+y) := by
  change law x y
  by_cases hx : 2*x.val ≤ m
  · exact one_side hx y
  have h := reflect (one_side (side hx) y)
  rwa [neg_neg] at h

end LatinGrid
