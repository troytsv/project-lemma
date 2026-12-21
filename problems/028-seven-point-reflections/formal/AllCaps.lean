import CapPhysical
import CapComplete

/-! Best uniform one-point deletion for every score cap. -/
namespace Seven
open Reflection019 Edge38 Finset

theorem exact38 {A : Finset ℤ} (n : A.card=7)
    (ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=2*y → x=y)
    (s : ((A ×ˢ A).image fun t => 2*t.1-t.2).card = 38) :
    ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun t => 2*t.1-t.2).card ≤ 30 := by
  by_contra! h
  exact Edge38.reduce Route38.Packets.ready (A:=A) ⟨n,ap,s,h⟩

theorem average {A : Finset ℤ} (n : A.card=7) :
    ∃ i ∈ A, 7 * score (A.erase i) ≤ 105 + 3*score A ∧ score (A.erase i) ≤ 36 := by
  by_contra! h
  have point : ∀ i ∈ A, 105 + 3*score A + 1 ≤ 7 * score (A.erase i) := by
    intro i hi
    by_contra! small
    have why := h i hi (by omega)
    have sz : (A.erase i).card=6 := by rw [card_erase_of_mem hi,n]
    have upper : score (A.erase i) ≤ ((A.erase i) ×ˢ (A.erase i)).card := card_image_le
    rw [card_product,sz] at upper
    omega
  have bound : (∑ _i ∈ A, (105 + 3 * score A + 1)) ≤
      ∑ i ∈ A, 7 * score (A.erase i) := sum_le_sum point
  rw [sum_const,n,smul_eq_mul,← mul_sum] at bound
  have known : (∑ i ∈ A, score (A.erase i)) ≤ 105 + 3*score A := SurviveSeven.total A n
  omega

set_option maxRecDepth 60000
set_option maxHeartbeats 0
theorem example37 : Profile [0,1,4,9,11,12,16] 37 [30,30,30,32,30,30,30] 30 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem example38 : Profile [0,2,8,9,20,22,26] 38 [31,30,32,30,30,30,31] 30 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem example39 : Profile [0,2,3,5,13,14,18] 39 [31,31,31,32,31,31,31] 31 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem example40 : Profile [0,2,3,8,10,21,25] 40 [32,32,32,32,32,32,32] 32 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem example42 : Profile [0,2,11,12,26,27,34] 42 [33,33,33,33,33,33,33] 33 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem example45 : Profile [0,2,7,19,24,26,27] 45 [34,34,34,34,34,35,34] 34 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem example47 : Profile [0,1,5,6,19,20,36] 47 [35,35,35,35,35,35,36] 35 := by
  unfold Profile ProgressionFree Best
  decide +kernel

theorem example49 : Profile [0,1,4,5,16,17,20] 49 [36,36,36,36,36,36,36] 36 := by
  unfold Profile ProgressionFree Best
  decide +kernel

def optimal (m : ℕ) : ℕ :=
  if m<33 then 0 else if m≤34 then 27 else if m=35 then 28 else if m=36 then 29
  else if m≤38 then 30 else if m=39 then 31 else if m≤41 then 32 else if m≤44 then 33
  else if m≤46 then 34 else if m≤48 then 35 else 36

theorem optimal_le (m b : ℕ) (bound : Bound m b) : optimal m ≤ b := by
  have p33 : 33≤m → 27≤b := requires bound exampleP
  have p35 : 35≤m → 28≤b := requires bound example35
  have p36 : 36≤m → 29≤b := requires bound example36
  have p37 : 37≤m → 30≤b := requires bound example37
  have p39 : 39≤m → 31≤b := requires bound example39
  have p40 : 40≤m → 32≤b := requires bound example40
  have p42 : 42≤m → 33≤b := requires bound example42
  have p45 : 45≤m → 34≤b := requires bound example45
  have p47 : 47≤m → 35≤b := requires bound example47
  have p49 : 49≤m → 36≤b := requires bound example49
  unfold optimal
  split_ifs <;> omega

theorem upper (m : ℕ) : Bound m (optimal m) := by
  intro A n ap low
  have lo : 33≤score A := (minimum A n ap).1
  by_cases small : m≤36
  · obtain ⟨i,hi,le⟩ := guarantee n ap
    exact ⟨i,hi,by unfold optimal; split_ifs <;> omega⟩
  by_cases edge : score A=38
  · obtain ⟨i,hi,le⟩ := exact38 n ap edge
    change score (A.erase i) ≤ 30 at le
    exact ⟨i,hi,by unfold optimal; split_ifs <;> omega⟩
  obtain ⟨i,hi,mass,sz⟩ := average n
  exact ⟨i,hi,by unfold optimal; split_ifs <;> omega⟩

/-- Exact uniform guarantee for *every* natural input cap m and output cap b.
Below 33 the quantified implication is vacuous. -/
theorem allCaps (m b : ℕ) :
    (∀ A : Finset ℤ, A.card=7 → (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=2*y → x=y) →
      ((A ×ˢ A).image fun q => 2*q.1-q.2).card ≤ m →
      ∃ i ∈ A, (((A.erase i) ×ˢ (A.erase i)).image fun q => 2*q.1-q.2).card ≤ b)
    ↔ (if m<33 then 0 else if m≤34 then 27 else if m=35 then 28 else if m=36 then 29
       else if m≤38 then 30 else if m=39 then 31 else if m≤41 then 32 else if m≤44 then 33
       else if m≤46 then 34 else if m≤48 then 35 else 36) ≤ b := by
  change Bound m b ↔ optimal m ≤ b
  refine ⟨optimal_le m b,?_⟩
  intro le A n ap cap
  obtain ⟨z,mem,ok⟩ := upper m A n ap cap
  exact ⟨z,mem,ok.trans le⟩

end Seven
