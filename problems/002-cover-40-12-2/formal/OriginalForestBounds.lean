import ExchangeForestGraph
import HeavyForestIncidence
import OriginalFrameAudit

namespace CoverForty.Incidence
open Finset ElevenCore

/-- Every edge supported by a matched pair consists of two distinct
coordinates whose blocks contain at least eight common physical points. -/
theorem representative_heavy_edges {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {S : Finset Point} (lo : S ⊆ low B) :
    ∀ e ∈ (representativeTriples B S).image (differingSupport B),
      e.card = 2 ∧ 8 ≤ (commonPoints B e).card := by
  rintro e he
  obtain ⟨⟨x,y⟩,pair,rfl⟩ := mem_image.mp he
  obtain ⟨pts,order,three⟩ := mem_filter.mp pair
  obtain ⟨xs,ys⟩ := mem_product.mp pts
  obtain ⟨a,b,ne,_,_,rx,ry,edge⟩ := triple_rows_split
    (mem_filter.mp (lo xs)).2 (mem_filter.mp (lo ys)).2 three
  rw [edge]
  exact ⟨card_pair ne,triple_differing_edge_heavy cap cov order.ne rx ry three⟩

theorem representative_forest_slots {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {S : Finset Point} (lo : S ⊆ low B)
    (forest : (ExchangeForest.graph ((representativeTriples B S).image (differingSupport B))).IsAcyclic) :
    let E := (representativeTriples B S).image (differingSupport B)
    E.card ≤ 5 ∧ (20 < (low B).card → E.card ≤ 4) := by
  have h := representative_heavy_edges (fun i => (full i).le) cov lo
  exact physical_heavy_forest_slots full cov _ (fun e he => (h e he).2)
    (ExchangeForest.sparse_of_acyclic _ (fun e he => (h e he).1) forest)

/-- The rank-four Gram bound follows from the actual incidence vectors by
setting the second population to the empty set. -/
theorem physical_low_gram {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) :
    961*(low B).card^2 ≤ 20370*(low B).card + 1575*totalBonus B := by
  have h := twin_frame cap cov ∅ (by simp)
  simp only [card_empty,Nat.cast_zero,mul_zero,zero_div,pow_two,
    add_zero,twinPairs,sum_empty] at h
  have rr : (961 : ℝ)*((low B).card:ℝ)^2 ≤ 20370*(low B).card + 1575*totalBonus B := by
    nlinarith only [h]
  exact_mod_cast rr

/-- Under the original structural bonus bound there are at most twenty-three
low points, without using the impossibility theorem or the mixed frame. -/
theorem original_population_range {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (q : totalBonus B ≤ 36) :
    20 ≤ (low B).card ∧ (low B).card ≤ 23 := by
  refine ⟨(population cap cov).1,?_⟩
  let n := (low B).card
  have h := physical_low_gram cap cov
  change 961*n^2 ≤ 20370*n + 1575*totalBonus B at h
  by_contra! above
  have hi : 24 ≤ n := above
  have hz : (0 : ℤ) ≤ n - 24 := sub_nonneg.mpr (by exact_mod_cast hi)
  have cast : (961 : ℤ)*(n:ℤ)^2 ≤ 20370*n + 1575*totalBonus B := by exact_mod_cast h
  have small : (totalBonus B:ℤ) ≤ 36 := by exact_mod_cast q
  nlinarith only [cast,small,hz,sq_nonneg ((n:ℤ)-24)]

/-- The forest and pair matching bound physical triples and equal pairs
separately. The low-only Gram inequality then restricts the population. -/
theorem original_structural_bounds {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (one : (doubledTypes B).card ≤ 1)
    {S : Finset Point} (lo : S ⊆ low B) (rows : Set.InjOn (row B) (S : Set Point))
    (few : ((low B) \ S).card ≤ 1)
    (distinct : Set.InjOn (differingSupport B) (representativeTriples B S : Set (Point × Point)))
    (forest : (ExchangeForest.graph ((representativeTriples B S).image (differingSupport B))).IsAcyclic) :
    (∑ x ∈ low B, (triplePartners B x).card) ≤ 12 ∧
    (∑ x ∈ low B, (equalPartners B x).card) ≤ 2 ∧
    totalBonus B ≤ 36 ∧ 20 ≤ (low B).card ∧ (low B).card ≤ 23 := by
  have cap (i : Block) := (full i).le
  have edges := (representative_forest_slots full cov lo forest).1
  rw [card_image_of_injOn distinct] at edges
  have ord := ordered_triples_le_representatives full cov lo rows few
  have dup := equalPartners_sum_le_two cap cov one
  have q := totalBonus_partners cov
  have small : totalBonus B ≤ 36 := by omega
  exact ⟨by omega,dup,small,original_population_range cap cov small⟩

#print axioms representative_forest_slots
#print axioms original_population_range
#print axioms original_structural_bounds
end CoverForty.Incidence
