import CCIndexed

namespace CriticalJoin
open Finset
set_option autoImplicit false

variable {α : Type*} {H : Finset (Finset α)} {V : Finset α}

variable {ι : Type*} [DecidableEq α] {I : Finset ι} {F : ι → Finset α}

private theorem unique_owner {U : Finset α} {parts : Finset (Finset α)}
    (dom : ∀ C ∈ parts, C.Nonempty ∧ C ⊆ U)
    (dis : (parts : Set (Finset α)).PairwiseDisjoint id)
    (unique : ∀ Q ∈ I.image F, (Q ∩ U).Nonempty → ∃! C, C ∈ parts ∧ Q ∩ U ⊆ C) :
    (parts : Set (Finset α)).PairwiseDisjoint (participants I F) := by
  intro X hx Y hy diff
  apply disjoint_left.mpr
  intro i ix iy
  obtain ⟨hi,a,ha⟩ := mem_filter.mp ix
  obtain ⟨_,b,hb⟩ := mem_filter.mp iy
  obtain ⟨af,ax⟩ := mem_inter.mp ha
  obtain ⟨bf,by'⟩ := mem_inter.mp hb
  have au : a ∈ F i ∩ U := mem_inter.mpr ⟨af,(dom X hx).2 ax⟩
  have bu : b ∈ F i ∩ U := mem_inter.mpr ⟨bf,(dom Y hy).2 by'⟩
  obtain ⟨C,⟨hc,sub⟩,_⟩ := unique _ (mem_image_of_mem F hi) ⟨a,au⟩
  have eq : X = C := by
    by_contra neq
    exact disjoint_left.mp (dis hx hc neq) ax (sub au)
  subst C
  exact disjoint_left.mp (dis hx hy diff) (sub bu) by'

/-- Labels are meetings and F gives the labels missed by each person. Components
use disjoint populations. Every absence list is retained with its actual IDs. -/
theorem indexed {r : ℕ} (covered : ∀ a ∈ V, ∃ i ∈ I, a ∈ F i)
    (need : ∀ J ⊆ I, (∀ a ∈ V, ∃ i ∈ J, a ∈ F i) → r+1 ≤ J.card) :
    ∃ U ⊆ V, ∃ parts : Finset (Finset α),
      (∀ C ∈ parts, C.Nonempty ∧ C ⊆ U) ∧
      (parts : Set (Finset α)).PairwiseDisjoint id ∧ parts.biUnion id = U ∧
      (parts : Set (Finset α)).PairwiseDisjoint (participants I F) ∧
      (∑ C ∈ parts, (participants I F C).card) ≤ I.card ∧
      r+1 = ∑ C ∈ parts, (I.image F).coveringNum C ∧
      (∀ C ∈ parts, 2*(I.image F).coveringNum C ≤ C.card+1 ∧
        (∀ a ∈ C, (participants I F C).filter (fun i => a ∈ F i) =
          I.filter (fun i => a ∈ F i)) ∧
        (∃ J ⊆ participants I F C, J.card = (I.image F).coveringNum C ∧
          ∀ a ∈ C, ∃ i ∈ J, a ∈ F i) ∧
        (∀ J ⊆ participants I F C, (∀ a ∈ C, ∃ i ∈ J, a ∈ F i) →
          (I.image F).coveringNum C ≤ J.card)) := by
  classical
  have raw : (I.image F).IsCoveredBy V := by
    intro a ha
    obtain ⟨i,hi,hit⟩ := covered a ha
    exact ⟨F i,mem_image_of_mem _ hi,hit⟩
  obtain ⟨J,sub,ct,cov⟩ := choose_ids covered
  have rank := (need J (Subset.trans sub (filter_subset _ _)) cov).trans_eq ct
  obtain ⟨U,uv,parts,_,_,dom,dis,un,unique,add,localCrit⟩ := extract raw rank
  have sep := unique_owner dom dis unique
  refine ⟨U,uv,parts,dom,dis,un,sep,?_,add,?_⟩
  · rw [← card_biUnion sep]
    apply card_le_card
    intro i hi
    obtain ⟨C,_,hc⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hc).1
  intro C hC
  have inc := Subset.trans (dom C hC).2 uv
  refine ⟨(localCrit C hC).2.2,fun _ h => loads h,
    choose_ids (fun x h => covered x (inc h)),?_⟩
  intro K hK hit
  exact id_bound (Subset.trans hK (filter_subset _ _)) hit

end CriticalJoin
