import ProfileEnergy
import ProfileRows
import ProfileWitnesses

namespace CoverForty.Incidence
open Finset
open CoverForty.ProfileChecker

/-- A full cover with twenty rank-four points has ordered low-overlap bonus
strictly above 52, for every distribution of repeated rows. -/
theorem twenty_bonus_gt_52 {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) : 52 < totalBonus B := by
  classical
  by_contra! q
  have cap (i : Block) := (full i).le
  obtain ⟨p,perm,w,valid⟩ := sizes_checked (profileSizes B) (profileSizes_mass cap cov n)
    (fun _ hx => profileSizes_bounds cap cov hx)
  let k := (saturatedHigh B).card
  let S := unsaturated p
  have keq : p.count 5 = k := (perm.count_eq 5).trans (profileSizes_count B 5)
  have hs : S.Perm (unsaturatedSizes B) := unsaturatedSizes_perm perm
  unfold Valid at valid
  dsimp only at valid
  rw [keq] at valid
  obtain ⟨scale,nonneg,_,strict⟩ := valid
  have frame := physical_energy full cov n q w.weight nonneg
  dsimp only at frame
  have eqH : ordinaryHigh B = unsaturatedTypes B := by
    ext T
    simp only [ordinaryHigh,unsaturatedTypes,mem_filter]
    constructor
    · rintro ⟨ht,ne⟩
      have le := (class_bounds cap cov ht).2.2
      exact ⟨ht,by omega⟩
    · rintro ⟨ht,lt⟩
      exact ⟨ht,by omega⟩
  rw [eqH] at frame
  have rowBound := physical_rowBound full cov n (k := k) scale hs w.weight w.transfer
  have traceEq := unsaturated_sum_by_size hs w.weight
  have baseEq := unsaturated_sum_by_size hs
    (fun m => 40*(mixedShift k)^2*w.weight m + (highNorm k)^2*(w.weight m)^2)
  change (20*lowNorm k + highNorm k * _)^2 ≤ (14-(k:ℚ))*_ at frame
  rw [traceEq,baseEq] at frame
  have hk := saturatedHigh_card_le_four cap cov n
  change k ≤ 4 at hk
  have dim : 0 ≤ 14-(k:ℚ) := by exact_mod_cast (show (k:ℤ) ≤ 14 by omega) |> sub_nonneg.mpr
  have nonstrict : (trace k S w.weight)^2 ≤ (14-(k:ℚ))*energy w.scale k S w.weight w.transfer := by
    apply frame.trans
    apply mul_le_mul_of_nonneg_left _ dim
    unfold energy baseEnergy
    apply add_le_add (le_refl _)
    exact rowBound
  exact (not_lt_of_ge nonstrict) strict

theorem at_least_two_doubles {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) : 2 ≤ (ElevenCore.doubledTypes B).card := by
  obtain ⟨x,hx,y,hy,eq⟩ := full_cover_has_double full cov
  have dup : (ElevenCore.doubledTypes B).Nonempty :=
    ⟨row B x, ElevenCore.mem_doubledTypes.mpr
      ⟨(mem_filter.mp hx).2,x,y,(mem_erase.mp hy).1.symm,rfl,eq.symm⟩⟩
  by_contra! small
  have pos := card_pos.mpr dup
  have one : (ElevenCore.doubledTypes B).card = 1 := by omega
  have n := one_double_twenty full cov one
  have lower := twenty_bonus_gt_52 full cov n
  obtain ⟨upper,div⟩ := one_double_bonus full cov one
  omega

#print axioms twenty_bonus_gt_52
#print axioms at_least_two_doubles
end CoverForty.Incidence
