import TwentySampleCuts

/-! Clean rows can be forced by the remaining budgets of any set of axes in a sample. -/
namespace CoverForty.TwentySample
open Finset Incidence SmallCore

def costly (G : Finset Mask) (a : Mask) := G.filter (fun T => 0 < rowExcess a T)

theorem count_clean (base : Prefix) (G axes : Finset Mask) (keep : axes ⊆ base.toFinset)
    (ok : PrefixGood (base + G.val)) :
    G.card ≤ (G \ axes.biUnion (costly G)).card + ∑ a ∈ axes, (8 - prefixCharge base a) := by
  have bound (a) (ha : a ∈ axes) : (costly G a).card ≤ 8 - prefixCharge base a := by
    have one : (costly G a).card ≤ ∑ T ∈ costly G a, rowExcess a T := by
      simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using (sum_le_sum (s := costly G a) (f := fun _ => (1 : ℕ))
        (fun _ ht => (mem_filter.mp ht).2))
    have all := one.trans (sum_le_sum_of_subset (f := rowExcess a) (filter_subset ..))
    have mem : a ∈ (base + G.val).toFinset := by
      rw [Multiset.toFinset_add]
      exact mem_union_left _ (keep ha)
    have charge := ok.1 a mem
    have eq : prefixCharge (base + G.val) a = prefixCharge base a + ∑ T ∈ G, rowExcess a T := by
      simp only [prefixCharge,Multiset.map_add,Multiset.sum_add]
      rfl
    rw [eq] at charge
    exact Nat.le_sub_of_add_le (by simpa only [Nat.add_comm (prefixCharge base a)] using
      (Nat.le_trans (Nat.add_le_add_left all (prefixCharge base a)) charge))
  have le := (card_biUnion_le (s := axes) (t := costly G)).trans (sum_le_sum bound)
  have sub : axes.biUnion (costly G) ⊆ G := by
    intro T h
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp h
    exact (mem_filter.mp ht).1
  have partition := card_sdiff_add_card_eq_card sub
  omega

end CoverForty.TwentySample
