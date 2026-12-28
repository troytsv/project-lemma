module

public import Lemma039.LatinBTBridge

@[expose] public section

open Finset LatinPhase LatinBetween
noncomputable section
namespace LatinStrict

variable {m : ℕ} [NeZero m]

/-- Each fibre of a primitive phase row has size m before label duplication. -/
theorem collisions {E : Type*} [Fintype E] {z : E → H m} {b : H m}
    (hz : thin z) (hb : b ∈ L m) (a : E) :
    (∑ c : E, if dot b (z a) = dot b (z c) then (1 : ℝ) else 0) ≤ 2*m := by
  let rot : Equiv.Perm (H m) :=
    { toFun := fun u => (-u.2,u.1)
      invFun := fun u => (u.2,-u.1)
      left_inv := by intro u; simp
      right_inv := by intro u; simp }
  have hr (u : H m) : dot b u = det b (rot u) := by
    change u.1*b.1 + u.2*b.2 = b.1*u.1 - b.2*(-u.2)
    ring
  let f : ZMod m → ℝ := fun w => if dot b (z a) = w then 1 else 0
  have hs : (∑ u : H m, f (dot b u)) = ∑ u : H m, f (det b u) := by
    refine Eq.trans ?_ (Equiv.sum_comp rot (fun u => f (det b u)))
    exact sum_congr rfl fun u _ => congrArg f (hr u)
  refine (phase_mass hz (fun u => f (dot b u)) (by
    intro u
    dsimp only [f]
    split <;> norm_num)).trans_eq ?_
  rw [hs, det_sum hb]
  simp [f]

/-- Distinct grid arguments remain separated even across the period boundary. -/
theorem separated {x y : ZMod m} (h : folded (arg x - arg y) < 1/(m:ℝ)) : x = y := by
  by_contra hxy
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hv : 1 ≤ (x-y).val :=
    Nat.pos_of_ne_zero (fun e => sub_ne_zero.mpr hxy ((ZMod.val_eq_zero _).mp e))
  have ht : arg (x-y) < 1 := (div_lt_one hm).mpr (by exact_mod_cast ZMod.val_lt (x-y))
  have hl : 1/(m:ℝ) ≤ arg (x-y) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv) hm.le
  have hu : 1/(m:ℝ) ≤ 1 - arg (x-y) := by
    rw [le_sub_iff_add_le, arg, ← add_div, div_le_iff₀ hm, one_mul, add_comm]
    exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt (x-y))
  have hn : 0 ≤ 1/(m:ℝ) := div_nonneg zero_le_one hm.le
  rw [(arg_sub x y).folded_eq, folded, Int.fract_eq_self.mpr ⟨hn.trans hl,ht⟩] at h
  linarith only [h, hn, le_min hl hu]

end LatinStrict
end
