import FiveReduction
import PublicationSpec

namespace CoverForty.FiveOrbit
open Finset

theorem eight_residual_designs : PublicationSpec.eightResidualDesigns := by
  unfold PublicationSpec.eightResidualDesigns
  rw [show PublicationSpec.fiveRowLayouts = eightReps by decide +kernel]
  change Feasible 40 12 15 ↔ _
  rw [feasible_iff_eight_residuals]
  simp only [Residual,L14.CoversPairs,coreSlots,decode,mem_filter,mem_univ,true_and]
  rfl

#print axioms eight_residual_designs
end CoverForty.FiveOrbit
