import FivePacking

namespace CoverForty.FivePacking
open Finset Incidence SmallCore

/-- A ten-singleton continuation has a row spending at most one surplus unit
on the five doubled types. Each doubled type has only two units left. -/
theorem cheap_singleton {F : Finset Mask} (fit : Admissible base F) (size : F.card = 10) :
    ∃ T ∈ F, (∑ j, rowExcess (core j) T) ≤ 1 := by
  have belongs (j : Fin 5) : core j ∈ base := by
    exact Multiset.mem_map.mpr ⟨(j,false),by simp,rfl⟩
  have shared : ∀ j k : Fin 5, rowExcess (core j) (core k) = if j = k then 3 else 0 := by
    decide +kernel
  have room (j : Fin 5) : protectedRoom base (core j) = 2 := by
    unfold protectedRoom prefixCharge base
    rw [Multiset.map_map]
    change 8 - (∑ p : Fin 5 × Bool, rowExcess (core j) (core p.1)) = 2
    simp [Fintype.sum_prod_type,shared,sum_add_distrib]
  have limit (j : Fin 5) := fit.protected_budget (core j) (belongs j)
  simp_rw [room] at limit
  have upper := sum_le_sum (s := univ) (fun j _ => limit j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at upper
  rw [sum_comm] at upper
  by_contra! expensive
  have lower := sum_le_sum (s := F) (f := fun _ => 2) (g := fun T => ∑ j, rowExcess (core j) T)
    (fun T ht => Nat.succ_le_of_lt (expensive T ht))
  simp only [sum_const,size,nsmul_eq_mul,Nat.cast_id] at lower
  exact (by decide : ¬ (10 * 2 ≤ 5 * 2)) (lower.trans upper)

#print axioms cheap_singleton
end CoverForty.FivePacking
