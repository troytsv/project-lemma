import CCBound

namespace CriticalJoin
open Finset
set_option autoImplicit false

variable {α : Type*} {H : Finset (Finset α)} {V : Finset α}

/-- Restricting the downward closure to any covered set leaves the
minimum number of original patterns unchanged. -/
theorem trace_number (c : H.IsCoveredBy V) :
    (H.downwardClosure.inducedFamily V).coveringNum V = H.coveringNum V := by
  have cov : H.downwardClosure.IsCoveredBy V := by
    intro x hx
    obtain ⟨Q,hQ,hxQ⟩ := c x hx
    exact ⟨Q,subset_downwardClosure H hQ,hxQ⟩
  exact (coveringNum_inducedFamily_eq_of_isLowerSet (isLowerSet_downwardClosure H) cov).trans
    (coveringNum_downwardClosure c)

/-- Extract exact demand from the original patterns; each nonempty projected
pattern belongs to exactly one connected critical component. -/
theorem extract [DecidableEq α] {r : ℕ} (c : H.IsCoveredBy V)
    (rank : r+1 ≤ H.coveringNum V) :
    ∃ U ⊆ V, ∃ parts : Finset (Finset α),
      (H.downwardClosure.inducedFamily U).IsCriticalCover U ∧ H.coveringNum U = r+1 ∧
      (∀ C ∈ parts, C.Nonempty ∧ C ⊆ U) ∧
      (parts : Set (Finset α)).PairwiseDisjoint id ∧
      parts.biUnion id = U ∧
      (∀ Q ∈ H, (Q ∩ U).Nonempty → ∃! C, C ∈ parts ∧ Q ∩ U ⊆ C) ∧
      r+1 = ∑ C ∈ parts, H.coveringNum C ∧
      (∀ C ∈ parts, (H.downwardClosure.inducedFamily C).IsCriticalCover C ∧
        ((H.downwardClosure.inducedFamily C).pairGraphOn C).Connected ∧
        2*H.coveringNum C ≤ C.card+1) := by
  have closed := isLowerSet_downwardClosure H
  have singles : ∀ x ∈ V, ({x} : Finset α) ∈ H.downwardClosure := by
    intro x hx
    obtain ⟨Q,hQ,hxQ⟩ := c x hx
    exact mem_downwardClosure.mpr ⟨Q,hQ,singleton_subset_iff.mpr hxQ⟩
  obtain ⟨U,sub,crit,val⟩ := exists_subset_isCriticalCover closed singles
    (rank.trans_eq (coveringNum_downwardClosure c).symm)
  obtain ⟨parts,dom,dis,un,unique,add,localCrit,_⟩ := isCriticalCover_components crit
  have traced : ∀ W ⊆ V, (H.downwardClosure.inducedFamily W).coveringNum W = H.coveringNum W :=
    fun _ inc => trace_number (fun x hx => c x (inc hx))
  refine ⟨U,sub,parts,crit,(traced U sub).symm.trans val,dom,dis,un,?_,?_,?_⟩
  · intro Q hQ hne
    apply unique _ _ hne
    exact mem_inducedFamily.mpr ⟨mem_downwardClosure.mpr ⟨Q,hQ,inter_subset_left⟩,
      inter_subset_right⟩
  · refine val.symm.trans (add.trans (sum_congr rfl ?_))
    intro C hC
    have cu := (dom C hC).2
    rw [inducedFamily_inducedFamily _ cu]
    exact traced C (Subset.trans cu sub)
  · intro C hC
    have cu := (dom C hC).2
    have twins := localCrit C hC
    rw [inducedFamily_inducedFamily _ cu] at twins
    refine ⟨twins.1,twins.2,?_⟩
    rw [← traced C (Subset.trans cu sub)]
    exact criticalOrder twins.1 twins.2

end CriticalJoin
