import OriginalBalancedFamily
import OriginalExchangeCycle
import OriginalForestBounds
import OriginalFrameSpec
import OriginalMarkedUpper

namespace CoverForty
open Incidence

example : PublicationSpec.fullAtMostOneDouble := OriginalMarkedUpper.allOne

/-- The finite exclusions supply the one-double bound. A balanced exchange
would produce two doubles in another full cover, so the matching gives
a forest. Counting its physical incidences yields the structural bounds. -/
theorem original_frame_bounds : PublicationSpec.originalFrameBounds := by
  intro B full cov
  have cap (i : Block) := (full i).le
  have one := OriginalMarkedUpper.allOne full cov
  obtain ⟨S,lo,rows,few,_⟩ := distinct_low_representatives cap cov one
  have impossible : ¬ Nonempty (BalancedPartnerFamily B) := by
    rintro ⟨p⟩
    let _ := p.finite
    exact no_balanced_partner_family full cov (fun _ => OriginalMarkedUpper.allOne)
      p.size p.donor p.target p.donor_inj p.target_inj p.disjoint p.target_four
      p.tails p.heads p.cores p.donor_row p.target_row p.tail_fresh p.head_fresh p.flow
  obtain ⟨distinct,forest⟩ := differingSupport_injective_acyclic_of_no_family full cov lo rows impossible
  obtain ⟨ordered,_,q,lower,upper⟩ := original_structural_bounds full cov one lo rows few distinct forest
  rw [physical_triples_twice] at ordered
  exact ⟨one,by change (representativeTriples B (low B)).card ≤ 6; omega,lower,upper,q⟩

/-- The original 13/70 weighted contradiction, with the independently
certified structural upper bound on the same physical covering. -/
theorem no_fifteen_via_original_frame : PublicationSpec.noFifteen := by
  intro h
  obtain ⟨B,full,cov⟩ := (feasible_iff_exact (by decide : 12 ≤ 40)).mp h
  have upper : totalBonus B ≤ 36 := (original_frame_bounds full cov).2.2.2.2
  exact (Nat.not_lt_of_ge upper) (large_bonus (fun i => (full i).le) cov)

#print axioms original_frame_bounds
#print axioms no_fifteen_via_original_frame

run_cmd do
  OriginalMarkedUpper.auditDependencies `CoverForty.no_fifteen_via_original_frame
    [`CoverForty.OriginalMarkedUpper.allOne, `CoverForty.Incidence.original_structural_bounds,
     `CoverForty.Incidence.no_balanced_partner_family,
     `CoverForty.Incidence.differingSupport_injective_acyclic_of_no_family,
     `CoverForty.Incidence.physical_heavy_forest_slots, `CoverForty.Incidence.large_bonus]
end CoverForty
