import PencilInjectiveMarked
import PublicationSpec

namespace CoverForty.CoreExtend
open Finset Incidence PencilRows

theorem nineteen_layout_contract : PublicationSpec.nineteenMarkedLayouts := by
  intro B full cov
  rcases nineteen_marked_layouts full cov with ⟨h,R,mem,τ,⟨mark⟩⟩ |
    ⟨h,R,mem,τ,⟨mark⟩⟩ | ⟨h,R,mem,τ,p,align,copies⟩
  all_goals
    change (PublicationSpec.repeatedLowTypes B).card = _ at h
    simp only [h]
  · refine ⟨by decide,R,?_,τ,mark.p,mark.align,mark.doubled⟩
    exact (show survivingMixed false = PublicationSpec.fiveRowLayouts.erase ![15,113,897,1170,7169]
      by decide +kernel) ▸ mem
  · refine ⟨by decide,R,?_,τ,mark.p,mark.align,mark.doubled⟩
    exact (show survivingMixed true = PublicationSpec.fiveRowLayouts.erase ![15,1170,113,897,7169]
      by decide +kernel) ▸ mem
  · refine ⟨by decide,R,?_,τ,p,fun j => (relabel_row B τ _).symm.trans (align j),copies⟩
    exact (show survivingFour = PublicationSpec.fiveNonpencilLayouts by decide +kernel) ▸ mem

theorem exterior_twin_contract : PublicationSpec.exteriorRepeatedType := by
  classical
  intro B full cov reps
  choose a ha using reps
  have ar (j : Fin 4) : row B (a j) = ray j := (ha j).trans (concrete_rays j).symm
  let S := univ.filter (fun x => x ∉ B 0 ∧ (PublicationSpec.pointType B x).card = 4)
  have eq : S = outsideLow B := by
    ext x
    change x ∈ univ.filter (fun y => y ∉ B 0 ∧ rank B y = 4) ↔
      x ∈ (univ.filter (fun y => rank B y = 4)) \ B 0
    simp only [mem_filter,mem_univ,true_and,mem_sdiff]
    exact and_comm
  change (S.image (row B)).card ≤ 8 ∧ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ row B x = row B y
  rw [eq]
  obtain ⟨_,w,hw,_⟩ := physical_words (fun i => (full i).le) cov a ar
  have sub : (outsideLow B).image (row B) ⊆ (lowWords B).image wordRow := by
    intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨w ⟨x,hx⟩,word_mem.mpr ⟨x,hx,hw ⟨x,hx⟩⟩,(hw ⟨x,hx⟩).symm⟩
  refine ⟨(card_le_card sub).trans (card_image_le.trans (pencil_words_le_eight full cov a ar)),?_⟩
  by_contra! hn
  exact no_injective_pencil full cov a ar (fun x hx y hy he => by
    by_contra ne
    exact hn x hx y hy ne he)

#print axioms nineteen_layout_contract
#print axioms exterior_twin_contract
end CoverForty.CoreExtend
