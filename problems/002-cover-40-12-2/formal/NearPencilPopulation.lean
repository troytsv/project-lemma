import NearPencilCore
import PencilEightBound
import FourBound

namespace CoverForty.PencilRows
open Finset Incidence

private def repeatedRays : Finset (Finset Block) := {ray 1,ray 2,ray 3}

private theorem repeatedRays_present {B : Blocks} {s : Fin 7 ↪ Point} (r : NearRays B s) :
    repeatedRays ⊆ ElevenCore.doubledTypes B := by
  have cases : ∀ T ∈ repeatedRays, ∃ i j : Fin 7, i ≠ j ∧ ray (nearLabel i) = T ∧ ray (nearLabel j) = T := by
    intro T h
    simp only [repeatedRays,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel
  intro T h
  obtain ⟨i,j,ne,hi,hj⟩ := cases T h
  have card : T.card = 4 := hi ▸ (by decide +kernel : ∀ k, (ray k).card = 4) (nearLabel i)
  exact ElevenCore.mem_doubledTypes.mpr
    ⟨card,s i,s j,fun eq => ne (s.injective eq),(r i).trans hi,(r j).trans hj⟩

/-- Charge an extra physical point only to a doubled exterior row. Three
different doubled rows have already been spent inside the common block. -/
theorem near_physical_word_count {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {s : Fin 7 ↪ Point} (r : NearRays B s) :
    (outsideLow B).card + 3 ≤ (lowWords B).card + (ElevenCore.doubledTypes B).card := by
  classical
  let X := outsideLow B
  let R := X.image (row B)
  let D := ElevenCore.doubledTypes B
  have allowance (T : Finset Block) (hT : T ∈ R) :
      (X.filter fun x => row B x = T).card ≤ 1 + (if T ∈ D then 1 else 0) := by
    obtain ⟨x,hx,rx⟩ := mem_image.mp hT
    have four : rank B x = 4 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    split_ifs with d
    · have m := multiplicity_le_two cap cov x four
      rw [rx] at m
      exact (card_le_card (filter_subset_filter _ (subset_univ X))).trans m
    · apply card_le_one.mpr
      intro y hy z hz
      by_contra ne
      have ht : T.card = 4 := rx ▸ four
      exact d (ElevenCore.mem_doubledTypes.mpr
        ⟨ht,y,z,ne,(mem_filter.mp hy).2,(mem_filter.mp hz).2⟩)
  have ct := sum_card_fiberwise_eq_card_filter X R (row B)
  have cut : X.filter (fun x => row B x ∈ R) = X :=
    filter_true_of_mem fun x hx => mem_image_of_mem _ hx
  rw [cut] at ct
  have sum := sum_le_sum allowance
  rw [ct,sum_add_distrib,← sum_filter] at sum
  simp only [sum_const,smul_eq_mul,Nat.mul_one] at sum
  have sep : Disjoint repeatedRays (R.filter (fun T => T ∈ D)) := by
    apply disjoint_left.mpr
    intro T hT ho
    have inside : (0 : Block) ∈ T := by
      simp only [repeatedRays,mem_insert,mem_singleton] at hT
      rcases hT with rfl | rfl | rfl <;> exact mem_insert_self ..
    obtain ⟨x,hx,rx⟩ := mem_image.mp (mem_filter.mp ho).1
    exact (mem_sdiff.mp hx).2 (mem_filter.mp (rx ▸ inside : 0 ∈ row B x)).2
  have card := card_le_card (union_subset (repeatedRays_present r)
    (show R.filter (fun T => T ∈ D) ⊆ D from fun _ h => (mem_filter.mp h).2))
  rw [card_union_of_disjoint sep] at card
  have three : repeatedRays.card = 3 := by decide +kernel
  obtain ⟨anch,ar⟩ := near_anchors r
  obtain ⟨_,w,hw,_⟩ := physical_words cap cov anch ar
  have sub : R ⊆ (lowWords B).image wordRow := by
    intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨w ⟨x,hx⟩,word_mem.mpr ⟨x,hx,hw ⟨x,hx⟩⟩,(hw ⟨x,hx⟩).symm⟩
  have rows := (card_le_card sub).trans card_image_le
  change repeatedRays.card + (R.filter (fun T => T ∈ D)).card ≤ D.card at card
  change X.card + 3 ≤ _ + D.card
  omega

/-- The center contains twelve physical low points with three doubled
types and at least eleven with four. -/
theorem near_center_lows {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {s : Fin 7 ↪ Point} (r : NearRays B s) :
    15 ≤ (low B ∩ B 0).card + (ElevenCore.doubledTypes B).card := by
  have physical := near_physical_word_count (fun i => (full i).le) cov r
  obtain ⟨a,ar⟩ := near_anchors r
  have words := pencil_words_le_eight full cov a ar
  have total := (population (fun i => (full i).le) cov).1
  have cut := card_sdiff_add_card_inter (low B) (B 0)
  change (outsideLow B).card + _ = _ at cut
  omega

theorem near_has_residual_low {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {s : Fin 7 ↪ Point} (r : NearRays B s) :
    ∃ x ∈ nearCenters B s, rank B x = 4 := by
  have n := near_center_lows full cov r
  have d := CoreExtend.doubled_types_le_four (fun i => (full i).le) cov
  have size : (nearCopies s).card = 7 := by simp [nearCopies]
  by_contra! no
  have sub : low B ∩ B 0 ⊆ nearCopies s := by
    intro x hx
    by_contra outside
    exact no x (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,outside⟩) (mem_filter.mp (mem_inter.mp hx).1).2
  have bound := card_le_card sub
  omega

#print axioms near_physical_word_count
#print axioms near_center_lows
#print axioms near_has_residual_low

theorem near_spare_omission {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {s : Fin 7 ↪ Point} (r : NearRays B s) :
    ∃ x ∈ nearCenters B s, rank B x = 4 ∧ (x ∉ B 13 ∨ x ∉ B 14) := by
  obtain ⟨x,hx,rank4⟩ := near_has_residual_low full cov r
  refine ⟨x,hx,rank4,?_⟩
  by_contra! both
  let A : Finset Block := {0,13,14}
  have dis : Disjoint petalBlocks A := by decide +kernel
  have three : A.card = 3 := by decide +kernel
  have sub : A ⊆ row B x := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (mem_sdiff.mp hx).1
    · exact both.1
    · exact both.2
  have count := card_le_card (union_subset (inter_subset_left : row B x ∩ petalBlocks ⊆ row B x) sub)
  rw [card_union_of_disjoint (dis.mono_left inter_subset_right),three] at count
  obtain ⟨a,ar⟩ := near_anchors r
  have lower := every_point_two_petals (fun i => (full i).le) cov a ar x
  change petalDegree B x + 3 ≤ rank B x at count
  omega

#print axioms near_spare_omission
end CoverForty.PencilRows
