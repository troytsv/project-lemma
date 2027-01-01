import CCRestriction

namespace CriticalJoin.Restrict
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {C D : Finset α}

/-- With no ID meeting both sides, a minimum cover splits into two covers
whose sizes can be charged to disjoint subsets of the chosen IDs. -/
theorem rank_union (cv : Covered I F (C ∪ D)) (sep : Separated I F C D) :
    rank I F (C ∪ D) = rank I F C + rank I F D := by
  classical
  apply le_antisymm
  · obtain ⟨L,sl,cl,hl⟩ := choose_ids (I := I) (F := F) (V := C)
      (fun x hx => cv x (mem_union.mpr (Or.inl hx)))
    obtain ⟨R,sr,cr,hr⟩ := choose_ids (I := I) (F := F) (V := D)
      (fun x hx => cv x (mem_union.mpr (Or.inr hx)))
    have sub : L ∪ R ⊆ I := union_subset
      (Subset.trans sl (filter_subset _ _)) (Subset.trans sr (filter_subset _ _))
    have hit : ∀ x ∈ C ∪ D, ∃ i ∈ L ∪ R, x ∈ F i := by
      intro x hx
      rcases mem_union.mp hx with hc | hd
      · obtain ⟨i,hi,h⟩ := hl x hc
        exact ⟨i,mem_union.mpr (Or.inl hi),h⟩
      · obtain ⟨i,hi,h⟩ := hr x hd
        exact ⟨i,mem_union.mpr (Or.inr hi),h⟩
    calc
      rank I F (C ∪ D) ≤ (L ∪ R).card := id_bound sub hit
      _ ≤ L.card + R.card := card_union_le _ _
      _ = rank I F C + rank I F D := by unfold rank; rw [cl,cr]
  · obtain ⟨J,sj,cj,hj⟩ := choose_ids (I := I) (F := F) (V := C ∪ D) cv
    have ji : J ⊆ I := Subset.trans sj (filter_subset _ _)
    have cut (S : Finset α) (hs : S ⊆ C ∪ D) :
        rank I F S ≤ (J ∩ active I F S).card := by
      refine id_bound (I := I) (F := F) (V := S) (J := J ∩ active I F S)
        (Subset.trans inter_subset_left ji) ?_
      intro x hx
      obtain ⟨i,hi,h⟩ := hj x (hs hx)
      exact ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨ji hi,⟨x,mem_inter.mpr ⟨h,hx⟩⟩⟩⟩,h⟩
    have dis : Disjoint (J ∩ active I F C) (J ∩ active I F D) := by
      apply disjoint_left.mpr
      intro i hi hj'
      change Disjoint (active I F C) (active I F D) at sep
      exact disjoint_left.mp sep (mem_inter.mp hi).2 (mem_inter.mp hj').2
    calc
      rank I F C + rank I F D ≤ (J ∩ active I F C).card + (J ∩ active I F D).card :=
        Nat.add_le_add (cut C subset_union_left) (cut D subset_union_right)
      _ = ((J ∩ active I F C) ∪ (J ∩ active I F D)).card :=
        (card_union_of_disjoint dis).symm
      _ ≤ J.card := card_le_card (union_subset inter_subset_left inter_subset_left)
      _ = rank I F (C ∪ D) := cj

end CriticalJoin.Restrict
