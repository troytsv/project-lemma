import TwentySampleOrderedChild

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice GradedPrice

private def doubleCodes : List ℕ := [212,263,537,1121]

def firstFourAxes : Finset Mask := (doubleCodes.map maskRow).toFinset

private theorem firstFourAxes_mem : firstFourAxes ⊆ (fixedPrefix 4 firstFour).toFinset :=
  by decide +kernel

private theorem firstFourAxes_room :
    (∑ a ∈ firstFourAxes, (8 - prefixCharge (fixedPrefix 4 firstFour) a)) = 8 :=
  by decide +kernel

/-- The clean candidates after meeting the singleton mark and removing the
already checked singleton exclusions. -/
def firstFourCleanCodes : List ℕ :=
  (chooseMasks (List.finRange 15) 4).filter (fun m =>
    m != 170 && (170 &&& m) != 0 && doubleCodes.all (fun a => maskRank (a &&& m) == 1) &&
      !badExtras.contains m)

def firstFourCleanPool : Finset Mask := (firstFourCleanCodes.map maskRow).toFinset

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1000000 in
theorem firstFourCleanPool_card : firstFourCleanPool.card = 46 := by decide +kernel

/-- Every sample in the first four-double layout contains at least three of
the forty-six clean singleton candidates, meeting all four doubled axes once. -/
theorem firstFour_clean_root {M : Prefix} (model : SampleModel 4 firstFour M) :
    ∃ C : Finset Mask, 3 ≤ C.card ∧ C ⊆ firstFourCleanPool ∧
      ∀ T ∈ C, T ∈ M.toFinset ∧ extra firstFour T ∧
        ∀ a ∈ firstFourAxes, (a ∩ T).card = 1 := by
  obtain ⟨F,fc,eq,rank,ok⟩ := singleton_sample (d := 4) (by decide) (R := firstFour) (by decide +kernel) model
  let base := fixedPrefix 4 firstFour
  let C := F \ firstFourAxes.biUnion (costly F)
  have good := (ok F Subset.rfl).1
  have enough := count_clean base F firstFourAxes firstFourAxes_mem good
  change F.card ≤ C.card + _ at enough
  rw [fc,firstFourAxes_room] at enough
  have memM {T : Mask} (inF : T ∈ F) : T ∈ M.toFinset := by
    rw [eq,Multiset.toFinset_add]
    exact mem_union_right _ (Multiset.mem_toFinset.mpr inF)
  have hit {a T : Mask} (ha : a ∈ base.toFinset) (ht : T ∈ F) : (a ∩ T).Nonempty := by
    apply model.2.1.2.1 _ _ _ (memM ht)
    rw [eq,Multiset.toFinset_add]
    exact mem_union_left _ ha
  have clean {T : Mask} (ht : T ∈ C) (a : Mask) (ha : a ∈ firstFourAxes) : (a ∩ T).card = 1 := by
    obtain ⟨inF,out⟩ := mem_sdiff.mp ht
    have pos := card_pos.mpr (hit (firstFourAxes_mem ha) inF)
    have zero : ¬ 0 < rowExcess a T := fun h =>
      out (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨inF,h⟩⟩)
    unfold rowExcess at zero
    omega
  refine ⟨C,by omega,?_,fun T ht =>
    ⟨memM (mem_sdiff.mp ht).1,(rank T (mem_sdiff.mp ht).1).2,clean ht⟩⟩
  intro T ht
  have inF := (mem_sdiff.mp ht).1
  obtain ⟨m,hm,rfl⟩ := rankMask_complete (rank T inF).1
  have mhit : 170 &&& m ≠ 0 := by
    have h := hit (by decide +kernel : maskRow 170 ∈ base.toFinset) inF
    intro e
    rw [← maskRow_and,e,maskRow_zero] at h
    exact not_nonempty_empty h
  have allUnits (a : ℕ) (ha : a ∈ doubleCodes) : maskRank (a &&& m) = 1 := by
    rw [maskRank_eq,maskRow_and]
    exact clean ht _ (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
  have noBad : m ∉ badExtras := fun h => excluded_extra model m h (memM inF)
  have fresh : m ≠ 170 := fun h => (rank _ inF).2 (4 : Fin 5) (by rw [h]; rfl)
  have notContains : badExtras.contains m = false := Bool.eq_false_iff.mpr (fun e => noBad (List.contains_iff_mem.mp e))
  have screened : m ∈ firstFourCleanCodes := by
    apply List.mem_filter.mpr
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
      List.all_eq_true, beq_iff_eq]
    exact ⟨hm,⟨⟨fresh,mhit⟩,allUnits⟩,notContains⟩
  exact List.mem_toFinset.mpr (List.mem_map_of_mem screened)

#print axioms firstFourCleanPool_card
#print axioms firstFour_clean_root
end CoverForty.TwentySample
