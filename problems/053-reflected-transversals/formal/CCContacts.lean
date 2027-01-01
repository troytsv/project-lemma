import CCSide
import CCOrder

namespace CriticalJoin.Restrict
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W T C : Finset α}

/-- Reinsert a single actual ID covering both deleted labels. -/
theorem rank_restore_pair (cv : Covered I F W) {i : ι} (hi : i ∈ I)
    {t x : α} (ht : t ∈ F i) (hx : x ∈ F i) :
    rank I F W ≤ rank I F ((W.erase t).erase x) + 1 := by
  classical
  have cu : Covered I F ((W.erase t).erase x) :=
    cv.mono (Subset.trans (erase_subset _ _) (erase_subset _ _))
  obtain ⟨J,sub,ct,hit⟩ := choose_ids (I := I) (F := F) (V := (W.erase t).erase x) cu
  have ss : insert i J ⊆ I := insert_subset hi (Subset.trans sub (filter_subset _ _))
  have all : ∀ a ∈ W, ∃ j ∈ insert i J, a ∈ F j := by
    intro a ha
    by_cases st : a = t
    · exact ⟨i,mem_insert_self _ _,st.symm ▸ ht⟩
    by_cases sx : a = x
    · exact ⟨i,mem_insert_self _ _,sx.symm ▸ hx⟩
    obtain ⟨j,hj,hf⟩ := hit a (mem_erase.mpr ⟨sx,mem_erase.mpr ⟨st,ha⟩⟩)
    exact ⟨j,mem_insert_of_mem hj,hf⟩
  calc
    rank I F W ≤ (insert i J).card := id_bound ss all
    _ ≤ J.card + 1 := card_insert_le _ _
    _ = rank I F ((W.erase t).erase x) + 1 := congrArg (· + 1) ct

/-- Restoring labels cannot connect the side until a contact is restored. -/
private theorem still_side {U : Finset α} (s : Side I F (W \ T) C)
    (cu : C ⊆ U) (uw : U ⊆ W) (none : ∀ t ∈ T, t ∈ U → ¬ Contact I F C t) :
    Side I F U C := by
  refine ⟨cu,s.2.1,disjoint_left.mpr ?_⟩
  intro i hc ho
  obtain ⟨hi,x,hx,hf⟩ := mem_active.mp ho
  obtain ⟨hu,nc⟩ := mem_sdiff.mp hx
  by_cases h : x ∈ T
  · exact none x h hu ⟨i,hc,hf⟩
  · have he : x ∈ (W \ T) \ C := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨uw hu,h⟩,nc⟩
    exact disjoint_left.mp s.2.2 hc (mem_active.mpr ⟨hi,x,he,hf⟩)

/-- Only the chosen side needs to be critical after deleting the cut.
The cut may be any nonempty set. The contacts are distinct labels. -/
theorem two_contacts_of_side (cv : Covered I F W) (crit : Critical I F W)
    (one : Unsplit I F W) (tw : T ⊆ W) (ne : T.Nonempty)
    (cc : Critical I F C) (s : Side I F (W \ T) C) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ Contact I F C x ∧ Contact I F C y := by
  have first : ∃ t ∈ T, Contact I F C t := by
    by_contra missing
    have live := still_side s (Subset.trans s.1 sdiff_subset) (Subset.refl W)
      (fun t ht _ hc => missing ⟨t,ht,hc⟩)
    obtain ⟨a,ha⟩ := ne
    have ac : a ∈ C := (one C live).symm ▸ tw ha
    exact (mem_sdiff.mp (s.1 ac)).2 ha
  obtain ⟨t,ht,tc⟩ := first
  refine ⟨t,ht,?_⟩
  by_contra second
  have ce : C ⊆ W.erase t := by
    intro a ha
    have h := mem_sdiff.mp (s.1 ha)
    exact mem_erase.mpr ⟨fun e => h.2 (e.symm ▸ ht),h.1⟩
  have rem : Side I F (W.erase t) C := by
    refine still_side s ce (erase_subset _ _) ?_
    exact fun y hy he hc => second ⟨y,hy,Ne.symm (mem_erase.mp he).1,tc,hc⟩
  obtain ⟨i,hi,hf⟩ := tc
  obtain ⟨hI,x,hx,g⟩ := mem_active.mp hi
  have dt := crit t (tw ht)
  have dx := lift_drop (cv.mono (erase_subset t W)) rem cc hx
  have restore := rank_restore_pair cv hI hf g
  omega

/-- Common interface for deleting a triple. No assumptions on weights,
sizes of the traces, or existence of a person hitting the entire triple. -/
theorem two_contacts (cv : Covered I F W) (crit : Critical I F W)
    (one : Unsplit I F W) (tw : T ⊆ W) (three : T.card = 3)
    (off : Critical I F (W \ T)) (s : Side I F (W \ T) C) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ Contact I F C x ∧ Contact I F C y :=
  two_contacts_of_side cv crit one tw (card_pos.mp (by omega))
    (critical_side (cv.mono sdiff_subset) off s) s

end CriticalJoin.Restrict
