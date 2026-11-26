import PencilPairCensus
import PencilSevenCenters
import PencilTransversePhysical

namespace CoverForty.PencilRows
open Finset Incidence

private theorem no_cross_hit {W : Finset Word}
    (same : ∀ P ∈ pairCovers W false, ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1)
    {i j : Fin 4} (ne : i ≠ j) (a b : Fin 3)
    (cover : ∀ w ∈ W, w i = a ∨ w j = b) : False := by
  let P : Finset Endpoint := {(i,a),(j,b)}
  have sep : (i,a) ≠ (j,b) := fun eq => ne (congrArg Prod.fst eq)
  have inP : (i,a) ∈ P := mem_insert_self ..
  have inQ : (j,b) ∈ P := mem_insert_of_mem (mem_singleton_self _)
  have mem : P ∈ pairCovers W false := by
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair sep⟩,?_⟩
    intro w hw
    rcases cover w hw with h | h
    · exact ⟨(i,a),inP,h⟩
    · exact ⟨(j,b),inQ,h⟩
  exact ne (same P mem _ inP _ inQ)

theorem no_transverse_pencil {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j)
    (tr : TransverseOnly B) : False := by
  have cap (i : Block) := (full i).le
  have dist : TwoDistances (lowWords B) := fun _ hw _ hv ne =>
    pencil_word_agreements cap cov anch ar hw hv ne
  obtain ⟨root,extra⟩ := transverse_sizes cap cov anch ar tr
  have mark := transverse_agreement_budget cap cov tr
  have eight := pencil_words_le_eight full cov anch ar
  have ext := (physical_words cap cov anch ar).1
  change 8 ≤ (outsideLow B).card at ext
  by_cases seven : (lowWords B).card = 7
  · have ex8 : (outsideLow B).card = 8 := by omega
    have sum := card_sdiff_add_card_inter (low B) (B 0)
    change (outsideLow B).card + _ = _ at sum
    have minimum := (population cap cov).1
    have sub : low B ∩ B 0 ⊆ B 0 := inter_subset_right
    have maximum := (card_le_card sub).trans (cap 0)
    have lowCount : (low B).card = 20 := by omega
    have same := eq_of_subset_of_card_le sub (by rw [full]; omega)
    have allLow (x : Point) (hx : x ∈ B 0) : rank B x = 4 :=
      (mem_filter.mp (mem_inter.mp (same.symm ▸ hx : x ∈ low B ∩ B 0)).1).2
    have many := four_exact_center_pairs full cov anch ar allLow lowCount (transverse_spare_unique tr allLow)
    have few := (seven_exact_pair_census _ seven root dist mark).1
    change 4 ≤ (pairCovers (lowWords B) true).card at many
    omega
  · have size : (lowWords B).card = 8 := by omega
    have same := (eight_hit_pair_census _ size root dist mark).2
    obtain ⟨i,j,a,b,ne,ma,mb⟩ := pencil_centers_force_two_missing full cov anch ar
      (fun _ _ h => regular_misses_of_no_cross cov (no_cross_hit same) h)
    have omitted (k : Fin 4) (c : Fin 3) (m : wordMarginal (lowWords B) k c = 0) :
        ∀ w ∈ lowWords B, w k ≠ c := by
      intro w hw eq
      have mem : w ∈ (lowWords B).filter (fun v => v k = c) := mem_filter.mpr ⟨hw,eq⟩
      exact (ne_of_gt (card_pos.mpr ⟨w,mem⟩)) m
    have bound := pencil_two_missing_bound cap cov anch ar ne a b (omitted i a ma) (omitted j b mb)
    omega

#print axioms no_transverse_pencil
end CoverForty.PencilRows
