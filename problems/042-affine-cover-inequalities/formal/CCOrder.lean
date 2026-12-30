import CCRestriction

namespace CriticalJoin.Restrict
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W : Finset α}

/-- A cover of the retained labels pays separately for every extracted part.
The intersections use the original IDs, including when two lists coincide. -/
private theorem parts_cost {U : Finset α} {parts : Finset (Finset α)}
    (dom : ∀ C ∈ parts, C.Nonempty ∧ C ⊆ U)
    (sep : (parts : Set (Finset α)).PairwiseDisjoint (participants I F))
    {J : Finset ι} (sub : J ⊆ I) (hit : ∀ a ∈ U, ∃ i ∈ J, a ∈ F i) :
    (∑ C ∈ parts, (I.image F).coveringNum C) ≤ J.card := by
  classical
  let f := fun C => J ∩ participants I F C
  have dis : (parts : Set (Finset α)).PairwiseDisjoint f := by
    intro C hC D hD diff
    apply disjoint_left.mpr
    intro i hi hj
    exact disjoint_left.mp (sep hC hD diff) (mem_inter.mp hi).2 (mem_inter.mp hj).2
  calc
    ∑ C ∈ parts, (I.image F).coveringNum C ≤ ∑ C ∈ parts, (f C).card := by
      refine sum_le_sum ?_
      intro C hC
      refine id_bound (V := C) (F := F) (J := f C) (Subset.trans inter_subset_left sub) ?_
      intro a ha
      obtain ⟨i,hi,hfi⟩ := hit a ((dom C hC).2 ha)
      exact ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr
        ⟨sub hi,⟨a,mem_inter.mpr ⟨hfi,ha⟩⟩⟩⟩,hfi⟩
    _ = (parts.biUnion f).card := (card_biUnion dis).symm
    _ ≤ J.card := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)

/-- At full demand, criticality prevents any labels from being discarded.
An extracted part then separates from its complement, so it is the whole. -/
theorem critical_order (cv : Covered I F W) (crit : Critical I F W)
    (one : Unsplit I F W) : 2 * rank I F W ≤ W.card + 1 := by
  classical
  cases eq : rank I F W with
  | zero => simp
  | succ r =>
    have need : ∀ J ⊆ I, (∀ a ∈ W, ∃ i ∈ J, a ∈ F i) → r+1 ≤ J.card := by
      intro J sub hit
      exact eq.symm.le.trans (id_bound sub hit)
    obtain ⟨U,uw,parts,dom,_,un,sep,_,add,bounds⟩ :=
      CriticalJoin.indexed (I := I) (F := F) (V := W) (r := r) cv need
    have wu : W ⊆ U := by
      intro x hx
      by_contra miss
      have cv' : Covered I F (W.erase x) := fun _ h => cv _ (mem_erase.mp h).2
      obtain ⟨J,sub,ct,hit⟩ := choose_ids (I := I) (F := F) (V := W.erase x) cv'
      have ue : U ⊆ W.erase x := by
        intro y hy
        exact mem_erase.mpr ⟨fun he => miss (he ▸ hy),uw hy⟩
      have le : r+1 ≤ rank I F (W.erase x) :=
        add.le.trans ((parts_cost dom sep (Subset.trans sub (filter_subset _ _))
          (fun _ hy => hit _ (ue hy))).trans_eq ct)
      have drop := crit x hx
      omega
    have live : parts.Nonempty := by
      by_contra empty
      rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at add
      omega
    obtain ⟨C,hC⟩ := live
    have whole : C = W := by
      refine one C ⟨Subset.trans (dom C hC).2 uw,(dom C hC).1,?_⟩
      change Disjoint (participants I F C) (participants I F (W \ C))
      apply disjoint_left.mpr
      intro i hi hj
      obtain ⟨hI,y,hy⟩ := mem_filter.mp hj
      obtain ⟨hf,hs⟩ := mem_inter.mp hy
      obtain ⟨hw,hnot⟩ := mem_sdiff.mp hs
      have hu : y ∈ parts.biUnion id := un.symm ▸ wu hw
      obtain ⟨D,hD,hd⟩ := mem_biUnion.mp hu
      have diff : C ≠ D := fun he => hnot (he.symm ▸ (show y ∈ D from hd))
      exact disjoint_left.mp (sep hC hD diff) hi
        (mem_filter.mpr ⟨hI,⟨y,mem_inter.mpr ⟨hf,hd⟩⟩⟩)
    rw [← eq]
    subst C
    exact (bounds W hC).1

end CriticalJoin.Restrict
