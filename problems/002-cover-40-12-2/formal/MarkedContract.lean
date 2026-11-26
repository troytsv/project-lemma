import MarkedCases
import PublicationSpec

namespace CoverForty.CoreExtend
open Incidence

theorem twenty_two_marked_layouts : PublicationSpec.markedCoverCases := by
  intro B full cov
  rcases marked_cases full cov with ⟨h,R,mem,τ,⟨mark⟩⟩ | ⟨h,R,mem,τ,⟨mark⟩⟩ | ⟨h,R,mem,τ,p,rows,copies⟩
  all_goals
    change (PublicationSpec.repeatedLowTypes B).card = _ at h
    simp only [h]
  · refine ⟨by decide,R,?_,τ,mark.p,mark.align,mark.doubled⟩
    exact (show PublicationSpec.fiveRowLayouts = FiveOrbit.eightReps by decide +kernel) ▸ mem
  · refine ⟨by decide,R,?_,τ,mark.p,mark.align,mark.doubled⟩
    exact (show PublicationSpec.fiveRowLayouts = FiveOrbit.eightReps by decide +kernel) ▸ mem
  · refine ⟨by decide,R,mem,τ,p,?_,copies⟩
    intro j
    exact (relabel_row B τ _).symm.trans (rows j)

#print axioms twenty_two_marked_layouts
end CoverForty.CoreExtend
