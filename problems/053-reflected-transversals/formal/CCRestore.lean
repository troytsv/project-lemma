import CCSmall

namespace CriticalJoin.Restrict.Common
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U C : Finset α} {x z : α}

/-- A touching triple and an opposite contact would restore the entire cut
and both side deletions without paying more than the rank off the cut. -/
theorem no_contact (cv : Covered I F W) (crit : Critical I F W)
    (off : Critical I F (W \ U)) (s : Side I F (W \ U) C) (uw : U ⊆ W)
    (hx : x ∈ C) (hz : z ∈ U) (v : Triple I F W (insert x (U.erase z))) :
    ¬ Contact I F ((W \ U) \ C) z := by
  classical
  rintro ⟨j,hj,zj⟩
  obtain ⟨ji,y,hy,yj⟩ := mem_active.mp hj
  obtain ⟨i,ii,eq⟩ := v.2
  have vi : insert x (U.erase z) ⊆ F i := by rw [← eq]; exact inter_subset_left
  have less : rank I F (W \ U) < rank I F W := by
    obtain ⟨M,sub,ct,hit⟩ := choose_ids (I := I) (F := F) (V := W.erase z)
      (cv.mono (erase_subset _ _))
    have le : rank I F (W \ U) ≤ rank I F (W.erase z) := by
      apply le_trans _ ct.le
      refine id_bound (Subset.trans sub (filter_subset _ _)) ?_
      intro a ha
      obtain ⟨hw,hu⟩ := mem_sdiff.mp ha
      exact hit a (mem_erase.mpr ⟨fun h => hu (h.symm ▸ hz),hw⟩)
    have drop := crit z (uw hz)
    omega
  let D := (W \ U) \ C
  have rest : Covered I F (W \ U) := cv.mono sdiff_subset
  have t : Side I F (W \ U) D := other_side s (fun e =>
    (mem_sdiff.mp hy).2 (e.symm ▸ (mem_sdiff.mp hy).1))
  have dx := critical_side rest off s x hx
  have dy := critical_side rest off t y hy
  have add : rank I F (W \ U) = rank I F C + rank I F D := rank_side rest s
  obtain ⟨L,sl,cl,hl⟩ := choose_ids (I := I) (F := F) (V := C.erase x)
    (rest.mono (Subset.trans (erase_subset _ _) s.1))
  obtain ⟨R,sr,cr,hr⟩ := choose_ids (I := I) (F := F) (V := D.erase y)
    (rest.mono (Subset.trans (erase_subset _ _) t.1))
  change L.card = rank I F (C.erase x) at cl
  change R.card = rank I F (D.erase y) at cr
  have sub : insert i (insert j (L ∪ R)) ⊆ I :=
    insert_subset ii (insert_subset ji (union_subset
      (Subset.trans sl (filter_subset _ _)) (Subset.trans sr (filter_subset _ _))))
  have hit : ∀ a ∈ W, ∃ p ∈ insert i (insert j (L ∪ R)), a ∈ F p := by
    intro a ha
    by_cases az : a = z
    · exact ⟨j,mem_insert_of_mem (mem_insert_self _ _),az.symm ▸ zj⟩
    by_cases au : a ∈ U
    · exact ⟨i,mem_insert_self _ _,vi (mem_insert_of_mem (mem_erase.mpr ⟨az,au⟩))⟩
    by_cases ax : a = x
    · exact ⟨i,mem_insert_self _ _,vi (mem_insert.mpr (Or.inl ax))⟩
    by_cases ay : a = y
    · exact ⟨j,mem_insert_of_mem (mem_insert_self _ _),ay.symm ▸ yj⟩
    by_cases ac : a ∈ C
    · obtain ⟨p,hp,ap⟩ := hl a (mem_erase.mpr ⟨ax,ac⟩)
      exact ⟨p,mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inl hp))),ap⟩
    · have ad : a ∈ D := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,au⟩,ac⟩
      obtain ⟨p,hp,ap⟩ := hr a (mem_erase.mpr ⟨ay,ad⟩)
      exact ⟨p,mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inr hp))),ap⟩
  apply (not_le.mpr less)
  calc
    rank I F W ≤ (insert i (insert j (L ∪ R))).card := id_bound sub hit
    _ ≤ (insert j (L ∪ R)).card + 1 := card_insert_le _ _
    _ ≤ (L ∪ R).card + 1 + 1 := Nat.add_le_add (card_insert_le _ _) (Nat.le_refl 1)
    _ ≤ L.card + R.card + 1 + 1 :=
      Nat.add_le_add (Nat.add_le_add (card_union_le _ _) (Nat.le_refl 1)) (Nat.le_refl 1)
    _ = rank I F (W \ U) := by omega

end CriticalJoin.Restrict.Common
