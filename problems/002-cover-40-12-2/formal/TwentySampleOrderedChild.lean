import TwentySampleScarcity

namespace CoverForty.TwentySample
open Finset Incidence SmallCore

/-- Branch on the earliest required clean row. Only paid or strictly later
clean rows remain in that child, and the whole sample decomposes unchanged. -/
theorem ordered_clean_child (base : Prefix) (G pool axes : Finset Mask)
    (domain : G ⊆ pool) (keep : axes ⊆ base.toFinset)
    (ok : PrefixGood (base + G.val))
    (scarce : (∑ a ∈ axes, (8 - prefixCharge base a)) < G.card)
    (key : Mask → ℕ) (inj : Set.InjOn key (pool : Set Mask)) :
    ∃ T ∈ G, (∀ a ∈ axes, (a ∩ T).card = 1) ∧
      G.erase T ⊆ pool.filter (fun U => (∃ a ∈ axes, 0 < rowExcess a U) ∨ key T < key U) ∧
      (T ::ₘ base) + (G.erase T).val = base + G.val ∧
      (G.erase T).card + 1 = G.card := by
  classical
  let H := G \ axes.biUnion (costly G)
  have count := count_clean base G axes keep ok
  change G.card ≤ H.card + _ at count
  have poss : H.Nonempty := card_pos.mp (by omega)
  have keys : (H.image key).Nonempty := poss.image key
  obtain ⟨T,ht,least⟩ := mem_image.mp ((H.image key).min'_mem keys)
  have tG := (mem_sdiff.mp ht).1
  have tN := (mem_sdiff.mp ht).2
  have fromBase (a : Mask) (ha : a ∈ axes) : a ∈ (base + G.val).toFinset := by
    rw [Multiset.toFinset_add]
    exact mem_union_left _ (keep ha)
  have toFull (U : Mask) (hu : U ∈ G) : U ∈ (base + G.val).toFinset := by
    rw [Multiset.toFinset_add]
    exact mem_union_right _ (Multiset.mem_toFinset.mpr hu)
  have exactly (a : Mask) (ha : a ∈ axes) : (a ∩ T).card = 1 := by
    have lower := card_pos.mpr (ok.2.1 a (fromBase a ha) T (toFull T tG))
    have upper : ¬ 0 < rowExcess a T := fun h => tN
      (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨tG,h⟩⟩)
    unfold rowExcess at upper
    omega
  refine ⟨T,tG,exactly,?_,?_,card_erase_add_one tG⟩
  · intro U hu
    obtain ⟨ne,uG⟩ := mem_erase.mp hu
    apply mem_filter.mpr
    refine ⟨domain uG,?_⟩
    by_cases hb : U ∈ axes.biUnion (costly G)
    · obtain ⟨a,ha,hc⟩ := mem_biUnion.mp hb
      exact Or.inl ⟨a,ha,(mem_filter.mp hc).2⟩
    · apply Or.inr
      have uH : U ∈ H := mem_sdiff.mpr ⟨uG,hb⟩
      have bound := (H.image key).min'_le (key U) (mem_image_of_mem _ uH)
      rw [← least] at bound
      exact lt_of_le_of_ne bound (fun eq => ne ((inj (domain tG) (domain uG) eq).symm))
  · have merge : T ::ₘ (G.erase T).val = G.val := by
      rw [erase_val]
      exact Multiset.cons_erase tG
    rw [Multiset.cons_add,add_comm base,← Multiset.cons_add,merge,add_comm]

#print axioms ordered_clean_child
end CoverForty.TwentySample
