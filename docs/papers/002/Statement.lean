import PublicationSpec
import OriginalFrameSpec

/-!
# Problem 002 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/PublicationSpec.lean` for `pairCover` (covering every pair),
`coveringNumber` (the least block count), and the residual hypotheses.
See `formal/OriginalFrameSpec.lean` for the original-frame classifications.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `CoverForty.TwentySample.no_first_marking`. -/
def claim_first_four_double_marking_impossible : Prop :=
  PublicationSpec.firstMarkedSampleImpossible

/-- Proof: `CoverForty.TwentySample.fifteen_layout_samples`. -/
def claim_fifteen_sample_layouts : Prop :=
  PublicationSpec.fifteenSampleLayouts

/-- Proof: `CoverForty.TwentySample.sample_contract`. -/
def claim_twenty_low_selection : Prop :=
  PublicationSpec.twentyLowSelection

/-- Proof: `CoverForty.TwentySample.forbidden_contract`. -/
def claim_twenty_one_singleton_cuts : Prop :=
  PublicationSpec.firstFourForbidden

/-- Proof: `CoverForty.CoreExtend.sixteen_layout_contract`. -/
def claim_sixteen_marked_layouts : Prop :=
  PublicationSpec.sixteenMarkedLayouts

/-- Proof: `CoverForty.CoreExtend.two_core_contract`. -/
def claim_two_core_feasibility : Prop :=
  PublicationSpec.twoCoreFeasibility

/-- Proof: `CoverForty.CoreExtend.transverse_contract`. -/
def claim_transverse_pencil : Prop :=
  PublicationSpec.excludesSingleTransverse

/-- Proof: `CoverForty.no_fifteen`. -/
def claim_no_fifteen : Prop :=
  PublicationSpec.noFifteen

/-- Proof: `CoverForty.ratio_four_upper`. -/
def claim_sixteen_construction : Prop :=
  PublicationSpec.sixteenConstruction

/-- Proof: `CoverForty.ratio_four_exact`. -/
def claim_exact_covering_number : Prop :=
  PublicationSpec.exactCoveringNumber

/-- Proof: `CoverForty.ratio_classification`. -/
def claim_family_classification : Prop :=
  PublicationSpec.familyClassification

/-- Proof: `CoverForty.scaled_bipartite_exact`. -/
def claim_scaled_bipartite : Prop :=
  PublicationSpec.scaledBipartite

/-- Proof: `CoverForty.scaled_bipartite_nine_rigidity`. -/
def claim_nine_block_rigidity : Prop :=
  PublicationSpec.nineBlockRigidity

/-- Proof: `CoverForty.scaled_bipartite_nine_unique`. -/
def claim_nine_block_uniqueness : Prop :=
  PublicationSpec.nineBlockUnique

/-- Proof: `CoverForty.Incidence.mean_bonus_gt_two`. -/
def claim_mean_overlap_bonus : Prop :=
  PublicationSpec.meanBonus

/-- Proof: `CoverForty.Incidence.duplicate_or_fork`. -/
def claim_duplicate_or_fork : Prop :=
  PublicationSpec.duplicateOrFork

/-- Proof: `CoverForty.all_scales_except_four`. -/
def claim_all_scales_except_four : Prop :=
  PublicationSpec.scalesExceptFour

/-- Proof: `CoverForty.TenCatalogue.doubled_types_le_nine`. -/
def claim_at_most_nine_doubles : Prop :=
  PublicationSpec.atMostNineDoubles

/-- Proof: `CoverForty.exists_singleton_low`. -/
def claim_singleton_low_type : Prop :=
  PublicationSpec.existsSingletonLow

/-- Proof: `CoverForty.Incidence.triple_partners_equal`. -/
def claim_triple_partner_matching : Prop :=
  PublicationSpec.tripleMatching

/-- Proof: `CoverForty.Incidence.feasible_iff_with_double`. -/
def claim_doubled_witness_reduction : Prop :=
  PublicationSpec.doubledWitnessReduction

/-- Proof: `CoverForty.DoubledAnchor.four_fixed_graphs`. -/
def claim_four_residual_graphs : Prop :=
  PublicationSpec.fourLayoutReduction

/-- Proof: `CoverForty.DoubledAnchor.ten_group_high`. -/
def claim_ten_point_cut_rank : Prop :=
  PublicationSpec.tenGroupHigh

/-- Proof: `CoverForty.DoubledAnchor.fixed_bounds`. -/
def claim_four_residual_bounds : Prop :=
  PublicationSpec.fourResidualBounds

/-- Proof: `CoverForty.Incidence.one_double_high_triple`. -/
def claim_one_double_high_triple : Prop :=
  PublicationSpec.oneDoubleHighTriple

/-- Proof: `CoverForty.Incidence.twenty_bonus_gt_52`. -/
def claim_twenty_low_bonus : Prop :=
  PublicationSpec.twentyBonusGt52

/-- Proof: `CoverForty.FiveOrbit.eight_residual_designs`. -/
def claim_eight_marked_residual_designs : Prop :=
  PublicationSpec.eightResidualDesigns

/-- Proof: `CoverForty.CoreExtend.nineteen_layout_contract`. -/
def claim_nineteen_marked_layouts : Prop :=
  PublicationSpec.nineteenMarkedLayouts

/-- Proof: `CoverForty.CoreExtend.exterior_twin_contract`. -/
def claim_outside_pencil_repeated_type : Prop :=
  PublicationSpec.exteriorRepeatedType

/-- Proof: `CoverForty.CoreExtend.twenty_one_marked_layouts`. -/
def claim_twenty_one_marked_layouts : Prop :=
  PublicationSpec.markedWithoutPencil

/-- Proof: `CoverForty.CoreExtend.pencil_degree_le_three`. -/
def claim_at_most_three_doubled_types_through_a_block : Prop :=
  PublicationSpec.threeThroughBlock

/-- Proof: `CoverForty.CoreExtend.twenty_two_marked_layouts`. -/
def claim_twenty_two_marked_layouts : Prop :=
  PublicationSpec.markedCoverCases

/-- Proof: `CoverForty.CoreExtend.doubled_types_le_four`. -/
def claim_at_most_four_doubled_types : Prop :=
  PublicationSpec.atMostFourDoubles

/-- Proof: `CoverForty.CoreExtend.full_doubled_types_le_four`. -/
def claim_full_at_most_four_doubled_types : Prop :=
  PublicationSpec.fullAtMostFourDoubles

/-- Proof: `CoverForty.CoreExtend.full_doubled_types_le_five`. -/
def claim_full_at_most_five_doubled_types : Prop :=
  PublicationSpec.fullAtMostFiveDoubles

/-- Proof: `CoverForty.CoreExtend.exact_five_survivors`. -/
def claim_exact_five_survivors : Prop :=
  PublicationSpec.exactFiveSurvivors

/-- Proof: `CoverForty.CoreExtend.doubled_types_le_six`. -/
def claim_at_most_six_doubled_types : Prop :=
  PublicationSpec.atMostSixDoubles

/-- Proof: `CoverForty.CoreExtend.doubled_types_le_seven`. -/
def claim_at_most_seven_doubled_types : Prop :=
  PublicationSpec.atMostSevenDoubles

/-- Proof: `CoverForty.Incidence.at_least_two_doubles`. -/
def claim_at_least_two_doubled_types : Prop :=
  PublicationSpec.twoDoubledTypes

/-- Proof: `CoverForty.OriginalMarkedUpper.allOne`. -/
def claim_marked_exclusions_at_most_one : Prop :=
  PublicationSpec.fullAtMostOneDouble

/-- Proof: `CoverForty.original_frame_bounds`. -/
def claim_original_forest_structural_bounds : Prop :=
  PublicationSpec.originalFrameBounds

/-- Proof: `CoverForty.no_fifteen_via_original_frame`. -/
def claim_original_weight_fifteen_block_exclusion : Prop :=
  PublicationSpec.noFifteen

end RefereeStatement
