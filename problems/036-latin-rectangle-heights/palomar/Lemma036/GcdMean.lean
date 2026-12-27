module

public import Lemma036.Resample
public import Lemma036.Williams

@[expose] public section

namespace LatinGrid
open Finset
variable {m : ℕ} [NeZero m]

def cost (v : ZMod m) := ((v.val.gcd m : ℕ) : ℚ)^2

theorem twice_cost (u : (ZMod m)ˣ) : cost ((u:ZMod m) + (u:ZMod m)) ≤ 4 := by
  let v := (u:ZMod m)
  let d := (v+v).val.gcd m
  have h₁ : d ∣ m := Nat.gcd_dvd_right _ _
  have h₂ : d ∣ (v+v).val := Nat.gcd_dvd_left _ _
  have hc : d.Coprime v.val := (ZMod.val_coe_unit_coprime u).symm.of_dvd_left h₁
  rw [ZMod.val_add,Nat.dvd_mod_iff h₁,← two_mul] at h₂
  have hd : d ∣ 2 := hc.dvd_of_dvd_mul_right h₂
  have hℚ : (d:ℚ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 2) hd
  change (d:ℚ)^2 ≤ 4
  nlinarith [Nat.cast_nonneg (α := ℚ) d]

theorem mean_cost (hm : sigma m ≤ 4) (j : ZMod m) :
    avg (fun v : (ZMod m)ˣ => cost (j-(v:ZMod m))) ≤ 32*m := by
  have hs : ∑ v : (ZMod m)ˣ, cost (j-(v:ZMod m)) ≤ ∑ v : ZMod m, cost (j-v) := by
    rw [← sum_image (s:=univ) (f := fun x : ZMod m => cost (j-x))
      (g:=fun v : (ZMod m)ˣ => (v:ZMod m)) Units.val_injective.injOn]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hw := weight_le_sigma.trans hm
  have hr := ratio_le.trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℚ) ≤ 2))
  have hw₀ : 0 ≤ weight m := sum_nonneg fun _ _ => by positivity
  have ht := Nat.totient_pos.mpr (NeZero.pos m)
  have h : (m:ℚ) / m.totient * weight m ≤ 32 := by
    have := mul_le_mul hr hw hw₀ (by norm_num)
    linarith
  unfold avg
  rw [ZMod.card_units_eq_totient]
  refine le_trans (div_le_div_of_nonneg_right hs (by positivity)) ?_
  change (∑ v : ZMod m, (lag j v:ℚ)^2) / _ ≤ _
  rw [row_mass,show (m:ℚ)^2 * weight m / (m.totient:ℚ) =
    ((m:ℚ)/m.totient * weight m)*m by ring]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem route_sub (hm : sigma m ≤ 4) (j : ZMod m) :
    avg (fun q : Route m => cost (j-(q.2:ZMod m))) ≤ 32*m := by
  rw [ave_prod]
  exact ave_le fun _ => mean_cost hm j

theorem route_add (hm : sigma m ≤ 4) (j : ZMod m) :
    avg (fun q : Route m => cost (j+(q.2:ZMod m))) ≤ 32*m := by
  have e (q : Route m) : cost (j+(q.2:ZMod m)) = cost (-j-(q.2:ZMod m)) := by
    rw [add_comm, ← sub_neg_eq_add]
    change (lag (q.2:ZMod m) (-j):ℚ)^2 = (lag (-j) (q.2:ZMod m):ℚ)^2
    rw [lag_comm]
  simp_rw [e]
  exact route_sub hm _

end LatinGrid
