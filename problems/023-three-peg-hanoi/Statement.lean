import PublicationSpec

/-!
# Problem 023 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `EC5.Game.classification`. -/
def claim_theorem_one : Prop :=
  PublicationSpec.theoremOne

/-- Proof: `EC5.HistorySpec.verified`. -/
def claim_theorem_two : Prop :=
  PublicationSpec.theoremTwo

/-- Proof: `EC5.HistorySpec.fastest`. -/
def claim_switch_tempo : Prop :=
  PublicationSpec.switchTempo

/-- Proof: `EC5.HistorySpec.single`. -/
def claim_switch_single : Prop :=
  PublicationSpec.switchSingle

/-- Proof: `EC5.HistorySpec.deadline_play`. -/
def claim_deadline_play : Prop :=
  PublicationSpec.deadlinePlay

/-- Proof: `EC5.Supplement.unfinished_has_move`. -/
def claim_lemma_three : Prop :=
  PublicationSpec.lemmaThree

/-- Proof: `EC5.Cert.five`. -/
def claim_lemma_four_opening : Prop :=
  PublicationSpec.lemmaFourOpening

/-- Proof: `EC5.Audit.arrivals`. -/
def claim_lemma_four_returns : Prop :=
  PublicationSpec.lemmaFourReturns

/-- Proof: `EC5.Contract.rules`. -/
def claim_physical_legality : Prop :=
  PublicationSpec.physicalLegality

/-- Proof: `EC5.Contract.neighbor_exposed`. -/
def claim_actual_priority : Prop :=
  PublicationSpec.actualPriority

/-- Proof: `EC5.Contract.transition`. -/
def claim_whole_history : Prop :=
  PublicationSpec.wholeHistory

/-- Proof: `EC5.Supplement.switch_rule`. -/
def claim_switch_retention : Prop :=
  PublicationSpec.switchRetention

/-- Proof: `EC5.SwitchTest.switch_only`. -/
def claim_switch_deletion : Prop :=
  PublicationSpec.switchDeletion

/-- Proof: `EC5.HistorySpec.history`. -/
def claim_physical_altered_prefix : Prop :=
  PublicationSpec.physicalAlteredPrefix

/-- Proof: `EC5.Audit.faithful`. -/
def claim_no_pass : Prop :=
  PublicationSpec.noPass

/-- Proof: `EC5.Game.common`. -/
def claim_common_play : Prop :=
  PublicationSpec.commonPlay

/-- Proof: `EC5.Audit.changed`. -/
def claim_six_no_infinite : Prop :=
  PublicationSpec.sixNoInfinite

/-- Proof: `EC5.exact_moves`. -/
def claim_physical_actions : Prop :=
  PublicationSpec.physicalActions

/-- Proof: `EC5.physical_project`. -/
def claim_project_all : Prop :=
  PublicationSpec.projectAll

/-- Proof: `EC5.return_shape`. -/
def claim_fresh_return : Prop :=
  PublicationSpec.freshReturn

/-- Proof: `EC5.return_key`. -/
def claim_return_projection : Prop :=
  PublicationSpec.returnProjection

/-- Proof: `EC5.Cert.closed`. -/
def claim_closure : Prop :=
  PublicationSpec.closure

/-- Proof: `EC5.Contract.return_ban`. -/
def claim_opening_refusal : Prop :=
  PublicationSpec.openingRefusal

/-- Proof: `EC5.Audit.diagram`. -/
def claim_switch_diagram : Prop :=
  PublicationSpec.switchDiagram

/-- Proof: `EC5.Audit.threeCorrection`. -/
def claim_three_correction : Prop :=
  PublicationSpec.threeCorrection

/-- Proof: `EC5.Audit.smallBounds`. -/
def claim_small_bounds : Prop :=
  PublicationSpec.smallBounds

/-- Proof: `EC5.manuscript`. -/
def claim_main_bundle : Prop :=
  PublicationSpec.mainBundle

end RefereeStatement
