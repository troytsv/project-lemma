module

public import Lemma040.Setup

@[expose] public section

namespace Heavy.Global
open Column Finset
set_option autoImplicit false

private theorem encode_rows (L : List (Finset Nat)) (sub : ∀ S ∈ L, S ⊆ range 16) :
    ∃ xs : List Nat, xs.map cells = L ∧ ∀ x ∈ xs, x < 2^16 := by
  induction L with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons S L ih =>
    obtain ⟨x,hx,eq⟩ := represent S (sub S (by simp))
    obtain ⟨xs,rows,small⟩ := ih (fun T h => sub T (List.mem_cons_of_mem _ h))
    refine ⟨x :: xs, ?_, ?_⟩
    · rw [List.map_cons, eq, rows]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact hx
      · exact small y h

/-- Encode every remaining four in P, including any marked zero-weight rows. -/
theorem residual {F : List Nat} {s : Frame} {P : Family} (hF : Root F) (hs : Fits F s)
    (hp : Eligible F P) (pos : Has F s P) (neg : Avoids s P) :
    ∃ xs, Rest F s P xs := by
  have used : fam s.fours ⊆ fours P \ fam F := by
    intro S h
    refine mem_sdiff.mpr ⟨?_, hs.apart S h⟩
    obtain ⟨x,hx,rfl⟩ := in_fam.mp h
    exact in_fours.mpr ⟨pos x (by simp [Frame.need,hx]), (count_card x).symm.trans (hs.size x hx)⟩
  let R := (fours P \ fam F) \ fam s.fours
  have actual : ∀ S ∈ R, (S ∈ P ∧ S.card = 4) ∧ S ∉ fam F ∧ S ∉ fam s.fours := by
    intro S h
    obtain ⟨h',hs'⟩ := mem_sdiff.mp h
    obtain ⟨h'',hf⟩ := mem_sdiff.mp h'
    exact ⟨in_fours.mp h'', hf, hs'⟩
  obtain ⟨xs,rows,small⟩ := encode_rows R.toList (fun S h =>
    hp.sub S (actual S (Finset.mem_toList.mp h)).1.1)
  have nd : (xs.map cells).Nodup := by rw [rows]; exact R.nodup_toList
  have cover : fam xs = R := by rw [fam, rows, Finset.toList_toFinset]
  have slots : xs.length + s.fours.length ≤ 4 := by
    have rootCard : (fam F).card = 6 := by
      rw [fam, List.toFinset_card_of_nodup hF.distinct, List.length_map, hF.six]
    have usedCard : (fam s.fours).card = s.fours.length := by
      rw [fam, List.toFinset_card_of_nodup hs.distinct, List.length_map]
    have room := Finset.card_le_card used
    rw [usedCard, card_sdiff_of_subset hp.chosen, rootCard] at room
    rw [← List.length_map cells, rows, Finset.length_toList]
    unfold R
    rw [card_sdiff_of_subset used, card_sdiff_of_subset hp.chosen, rootCard, usedCard]
    have cap := hp.cap
    omega
  have mem : ∀ x ∈ xs, cells x ∈ R := by
    intro x hx
    rw [← cover]
    exact in_fam.mpr ⟨x,hx,rfl⟩
  refine ⟨xs, ⟨List.Nodup.of_map cells nd, slots, ?_, ?_⟩, nd, cover⟩
  · intro x hx
    obtain ⟨⟨inP,size⟩,notRoot,notUsed⟩ := actual _ (mem x hx)
    refine ⟨small x hx, (count_card x).trans size, ?_, ?_⟩
    · intro a ha
      exact (intersects_iff x a).mpr (hp.pair _ inP _ (pos a ha))
    · intro ht
      simp only [Frame.taken, List.mem_append, or_assoc] at ht
      rcases ht with h | h | h
      · exact notUsed (in_fam.mpr ⟨x,h,rfl⟩)
      · exact notRoot (in_fam.mpr ⟨x,h,rfl⟩)
      · exact neg x h inP
  · intro x hx y hy
    exact (intersects_iff x y).mpr
      (hp.pair _ (actual _ (mem x hx)).1.1 _ (actual _ (mem y hy)).1.1)

end Heavy.Global
