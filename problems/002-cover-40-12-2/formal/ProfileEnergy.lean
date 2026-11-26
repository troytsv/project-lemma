import ProfileFrame
import LowEnergy
import ProfileChecker

/-! The rational frame inequality on the actual rank-five type quotient. -/
namespace CoverForty.Incidence
open Finset
open CoverForty.ProfileChecker
noncomputable section

theorem mixedCost_ordinary {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) :
    mixedCost B = ∑ T ∈ ordinaryHigh B, copies B T * lowCost B T := by
  unfold mixedCost
  symm
  apply sum_subset (filter_subset _ _)
  intro T ht miss
  have sat : copies B T = 5 := by
    by_contra other
    exact miss (mem_filter.mpr ⟨ht,other⟩)
  have budget := high_residual_budget full cov n ht
  rw [sat] at budget
  change lowCost B T + _ + _ = _ at budget
  have zero : lowCost B T = 0 := by omega
  simp [zero]

private theorem rat_constants (k : ℕ) :
    ((lowShift k : ℚ) : ℝ) = profileLowShift k ∧
    ((mixedShift k : ℚ) : ℝ) = profileMixedShift k ∧
    ((highShift k : ℚ) : ℝ) = profileHighShift k ∧
    ((lowNorm k : ℚ) : ℝ) = profileLowDiag k ∧
    ((highNorm k : ℚ) : ℝ) = profileHighDiag k := by
  simp [lowShift,mixedShift,highShift,lowNorm,highNorm,projection,
    profileLowShift,profileMixedShift,profileHighShift,profileLowDiag,profileHighDiag,profileDelta_eq]

set_option maxHeartbeats 800000 in
theorem physical_energy {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) (q : totalBonus B ≤ 52)
    (W : ℕ → ℚ) (pos : ∀ m ∈ List.range 6, 0 ≤ W m) :
    let k := (saturatedHigh B).card
    let H := ordinaryHigh B
    let m := copies B
    (20*lowNorm k + highNorm k * ∑ T ∈ H, W (m T))^2 ≤
      (14-(k:ℚ)) * (20*(lowNorm k)^2 + 380*(lowShift k)^2 + 100*lowLinear k + 52 +
        (∑ T ∈ H, (40*(mixedShift k)^2*W (m T) + (highNorm k)^2*(W (m T))^2)) +
        ∑ T ∈ H, (slack k (m T) (W (m T)) * lowCost B T +
          ∑ S ∈ H.erase T, W (m T)*W (m S)*((rowExcess T S : ℚ)-highShift k)^2)) := by
  classical
  let k := (saturatedHigh B).card
  let H := ordinaryHigh B
  let m := copies B
  let w (T : Finset Block) : ℝ := W (m T)
  have cap (i : Block) := (full i).le
  have bound (T : Finset Block) (ht : T ∈ H) := class_bounds cap cov (mem_filter.mp ht).1
  have frame := profile_frame full cov n w
  dsimp only at frame ⊢
  change (20*profileLowDiag k + profileHighDiag k * ∑ T ∈ H, w T)^2 ≤ _ at frame
  let a := profileLowShift k
  let b := profileMixedShift k
  let h := profileHighShift k
  let l := profileLowDiag k
  let u := profileHighDiag k
  have lr : 3-a = l := by dsimp [a,l,profileLowShift,profileLowDiag]; ring
  have lowEq := projected_low_energy full cov n a
  rw [lr] at lowEq
  have mixed (T : Finset Block) (ht : T ∈ H) :
      w T * (∑ x ∈ low B, ((rowExcess T (row B x) : ℝ)-b)^2) ≤
        w T * (20*b^2 + ((min 3 (5/m T) : ℕ)-2*b)*(lowCost B T)) := by
    obtain ⟨_,minT,maxT⟩ := bound T ht
    change 1 ≤ m T at minT
    change m T ≤ 5 at maxT
    have nonneg : 0 ≤ w T := by
      change (0:ℝ) ≤ (W (m T):ℝ)
      exact_mod_cast pos (m T) (List.mem_range.mpr (by omega))
    apply mul_le_mul_of_nonneg_left _ nonneg
    have step := projected_cross_energy cap cov n (mem_filter.mp ht).1 b
    change _ ≤ 20*b^2 + ((if m T = 1 then 3 else if m T = 2 then 2 else 1)-2*b)*_ at step
    interval_cases hm : m T <;> norm_num [hm] at step ⊢ <;> exact step
  have cm : (mixedCost B : ℝ) = ∑ T ∈ H, (m T : ℝ) * (lowCost B T : ℝ) := by
    exact_mod_cast mixedCost_ordinary full cov n
  have hq : (totalBonus B : ℝ) ≤ 52 := by exact_mod_cast q
  have hk : k ≤ 4 := saturatedHigh_card_le_four cap cov n
  have factor : 0 ≤ 14-(k:ℝ) := by exact_mod_cast (show (k:ℤ) ≤ 14 by omega) |> sub_nonneg.mpr
  have totalMixed := sum_le_sum mixed
  have coeff (T : Finset Block) :
      ((slack k (m T) (W (m T)) : ℚ):ℝ) =
        2*w T*((min 3 (5/m T) : ℕ)-2*b) - m T*(1-2*a) := by
    simp [slack,lowLinear,w,a,b,(rat_constants k).1,(rat_constants k).2.1]
  have transformed : (20*l + u * ∑ T ∈ H, w T)^2 ≤ (14-(k:ℝ)) *
      (20*l^2+380*a^2+100*(1-2*a)+52 +
        (∑ T ∈ H, (40*b^2*w T+u^2*(w T)^2)) +
        ∑ T ∈ H, (((slack k (m T) (W (m T)) : ℚ):ℝ) * lowCost B T +
          ∑ S ∈ H.erase T, w T*w S*((rowExcess T S : ℝ)-h)^2)) := by
    apply frame.trans
    apply mul_le_mul_of_nonneg_left _ factor
    change (∑ x ∈ low B, ∑ y ∈ low B, ((hits B x y : ℝ)-(1+a))^2) +
      2*(∑ T ∈ H, w T * _) + (∑ T ∈ H, (w T)^2*u^2) + _ ≤ _
    rw [lowEq,cm]
    simp_rw [coeff]
    have rearrange (T : Finset Block) :
        (2*w T*((min 3 (5/m T) : ℕ)-2*b)-m T*(1-2*a))*(lowCost B T) =
        2*(w T*((min 3 (5/m T) : ℕ)-2*b)*(lowCost B T))-
        (1-2*a)*((m T:ℝ)*(lowCost B T)) := by ring
    simp_rw [rearrange]
    have atRow (T : Finset Block) : w T*(20*b^2+((min 3 (5/m T) : ℕ)-2*b)*(lowCost B T)) =
      (20*b^2)*w T+w T*((min 3 (5/m T) : ℕ)-2*b)*(lowCost B T) := by ring
    simp_rw [atRow] at totalMixed
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at totalMixed ⊢
    have rev : (∑ T ∈ H, (w T)^2*u^2) = u^2*(∑ T ∈ H, (w T)^2) := by
      rw [← sum_mul,mul_comm]
    rw [rev]
    linarith only [hq,totalMixed]
  obtain ⟨ca,cb,ch,cl,cu⟩ := rat_constants k
  have co : ((lowLinear k : ℚ):ℝ) = 1-2*a := by simp [lowLinear,ca,a]
  exact_mod_cast (by
    push_cast
    simpa only [ca,cb,ch,cl,cu,co,w,l,u,a,b,h,k,H,m] using transformed :
    (((20*lowNorm k+highNorm k*∑ T ∈ H, W (m T))^2 : ℚ):ℝ) ≤
      (((14-(k:ℚ))*(20*(lowNorm k)^2+380*(lowShift k)^2+100*lowLinear k+52+
        (∑ T ∈ H, (40*(mixedShift k)^2*W (m T)+(highNorm k)^2*(W (m T))^2))+
        ∑ T ∈ H, (slack k (m T) (W (m T))*lowCost B T+
          ∑ S ∈ H.erase T, W (m T)*W (m S)*((rowExcess T S:ℚ)-highShift k)^2)):ℚ):ℝ))

#print axioms physical_energy
end
end CoverForty.Incidence
