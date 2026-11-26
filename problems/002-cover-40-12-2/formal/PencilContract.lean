import PencilMarked
import MarkedContract

namespace CoverForty.CoreExtend
open Incidence

theorem twenty_one_marked_layouts : PublicationSpec.markedWithoutPencil := by
  intro B full cov
  let d := (PublicationSpec.repeatedLowTypes B).card
  by_cases h : d = 4
  · obtain ⟨R,mem,τ,p,align,doubles⟩ := exact_four_survivors full cov h
    change d ∈ _ ∧ _
    refine ⟨by rw [h]; decide,R,?_,τ,p,fun j => (relabel_row B τ _).symm.trans (align j),?_⟩
    · change R ∈ (if d = 4 then _ else _)
      rw [ite_eq_left h]
      exact (show survivingFour = PublicationSpec.fiveNonpencilLayouts by decide +kernel) ▸ mem
    · change ∀ j, _ ↔ (if d = 2 then _ else if d = 3 then _ else _)
      rw [h]
      exact doubles
  · obtain ⟨ds,R,mem,τ,p,align,doubles⟩ := twenty_two_marked_layouts full cov
    refine ⟨ds,R,?_,τ,p,align,doubles⟩
    change R ∈ (if d = 4 then _ else _) at mem ⊢
    simpa only [ite_eq_right h] using mem

#print axioms twenty_one_marked_layouts
end CoverForty.CoreExtend
