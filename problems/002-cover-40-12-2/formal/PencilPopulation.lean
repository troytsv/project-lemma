import PencilWordFamily

namespace CoverForty.PencilRows
open Finset Incidence

theorem exterior_low_iff {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) :
    outsideLow B = exterior B \ (B 13 ∪ B 14) := by
  ext x
  have left : x ∈ outsideLow B ↔ rank B x = 4 ∧ x ∉ B 0 := by simp [outsideLow,low]
  have right : x ∈ exterior B \ (B 13 ∪ B 14) ↔ x ∉ B 0 ∧ x ∉ B 13 ∧ x ∉ B 14 := by simp [exterior]
  rw [left,right]
  by_cases c : x ∈ B 0
  · simp [c]
  obtain ⟨w,proj⟩ := outside_is_word full cov slots r x c
  have pc : (row B x ∩ petalBlocks).card = 4 := proj ▸ word_size w
  have outside (i : Block) (hi : i ∈ row B x) : i ∉ petalBlocks → i = 13 ∨ i = 14 := by
    intro missing
    have all : ∀ b : Block, b ∉ petalBlocks → b = 0 ∨ b = 13 ∨ b = 14 := by decide +kernel
    exact (all i missing).resolve_left (fun eq => c (eq ▸ (mem_filter.mp hi).2))
  have spareOutside : (13 : Block) ∉ petalBlocks ∧ (14 : Block) ∉ petalBlocks := by decide +kernel
  constructor
  · rintro ⟨size,_⟩
    have eq : row B x ∩ petalBlocks = row B x := eq_of_subset_of_card_le inter_subset_left (pc ▸ size.le)
    have mem (i : Block) (h : x ∈ B i) : i ∈ petalBlocks := by
      have e : i ∈ row B x := mem_filter.mpr ⟨mem_univ _,h⟩
      exact (mem_inter.mp (eq.symm ▸ e : i ∈ row B x ∩ petalBlocks)).2
    exact ⟨c,fun h => spareOutside.1 (mem _ h),fun h => spareOutside.2 (mem _ h)⟩
  · rintro ⟨_,a,b⟩
    have sub : row B x ⊆ petalBlocks := by
      intro i hi
      by_contra no
      rcases outside i hi no with rfl | rfl
      · exact a (mem_filter.mp hi).2
      · exact b (mem_filter.mp hi).2
    rw [inter_eq_left.mpr sub] at pc
    exact ⟨pc,c⟩

theorem four_spare_overlap_large {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) (d4 : (ElevenCore.doubledTypes B).card = 4)
    (both : centers B slots ⊆ B 13 ∩ B 14) : 12 ≤ (lowWords B).card := by
  classical
  let C := centers B slots
  let X := exterior B
  obtain ⟨cx,cc⟩ := sizes full r
  change X.card = 28 at cx
  change C.card = 4 at cc
  have separated : Disjoint C X := disjoint_left.mpr (fun _ hc hx =>
    (mem_sdiff.mp hx).2 (mem_sdiff.mp hc).1)
  have sides (i : Block) (sub : C ⊆ B i) : (X ∩ B i).card ≤ 8 := by
    have bound := card_le_card (s := C ∪ (X ∩ B i)) (t := B i) (union_subset sub inter_subset_right)
    rw [card_union_of_disjoint (separated.mono_right inter_subset_left),cc,full] at bound
    omega
  have a := sides 13 (fun _ h => (mem_inter.mp (both h)).1)
  have b := sides 14 (fun _ h => (mem_inter.mp (both h)).2)
  have cut := card_sdiff_add_card_inter X (B 13 ∪ B 14)
  rw [inter_union_distrib_left] at cut
  have budget := card_union_le (X ∩ B 13) (X ∩ B 14)
  rw [low_words_card (fun i => (full i).le) cov r d4,exterior_low_iff full cov r]
  change 12 ≤ (X \ (B 13 ∪ B 14)).card
  omega

#print axioms four_spare_overlap_large
end CoverForty.PencilRows
