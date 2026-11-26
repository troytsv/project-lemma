import PublicationSpec
import CoveringNumber
import BipartiteExact

/-! The independent specification and proof development use the same models. -/

example : PublicationSpec.pairCover = CoverForty.Feasible := rfl
example : PublicationSpec.coveringNumber = CoverForty.coveringNumber := rfl
example : PublicationSpec.crossCover = CoverForty.BipartiteCover := rfl
