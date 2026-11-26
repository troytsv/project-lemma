import TwentySamplePool

/-! Share fifteen coordinate loads across the row-budget constraints. -/
namespace CoverForty.TwentySample
open Finset Incidence SmallCore

theorem charge_from_loads (M : Prefix) (T : Mask) (hit : ∀ R ∈ M, (T ∩ R).Nonempty) :
    (∑ i ∈ T, prefixLoad M i) = prefixCharge M T + M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [prefixLoad,prefixCharge]
  | cons R M ih =>
    have positive := card_pos.mpr (hit R (Multiset.mem_cons_self ..))
    have part := ih (fun U hu => hit U (Multiset.mem_cons_of_mem hu))
    have step (i : Block) : prefixLoad (R ::ₘ M) i = prefixLoad M i + if i ∈ R then 1 else 0 := by
      by_cases h : i ∈ R <;> simp [prefixLoad,h,add_comm]
    simp_rw [step]
    rw [sum_add_distrib,part]
    have sum : (∑ i ∈ T, (if i ∈ R then 1 else 0 : ℕ)) = (T ∩ R).card := by
      rw [← sum_filter]
      simp [filter_mem_eq_inter]
    rw [sum]
    simp only [prefixCharge,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,rowExcess] at *
    omega

theorem charge_le_iff (M : Prefix) (size : M.card = 20) (T : Mask)
    (hit : ∀ R ∈ M, (T ∩ R).Nonempty) :
    prefixCharge M T ≤ 8 ↔ (∑ i ∈ T, prefixLoad M i) ≤ 28 := by
  rw [charge_from_loads M T hit,size]
  omega

#print axioms charge_le_iff
end CoverForty.TwentySample
