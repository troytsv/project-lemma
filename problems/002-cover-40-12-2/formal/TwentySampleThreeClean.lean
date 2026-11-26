import TwentySample1920
import TwentySampleFastTest

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice GradedPrice

private def triadCodes : List ℕ := [928,1416,1666]
private def triad : Finset Mask := (triadCodes.map maskRow).toFinset
private def triadBase := fixedPrefix 4 firstFour + triad.val
private def seedCodes := triadCodes ++ numericFixedCodes 4 firstFour
private def axesCodes : List ℕ := [263,537,1121]
private def axes : Finset Mask := (axesCodes.map maskRow).toFinset

private def remainingCandidates : List ℕ :=
  (chooseMasks (List.finRange 15) 4).filter (fun m =>
    !seedCodes.contains m && axesCodes.all (fun a => fastRank (a &&& m) == 1) &&
      fastRowTest (m :: seedCodes))

private def sixRemaining : List ℕ := [6273,10369,12417,18561,20609,24705]

set_option maxRecDepth 100000 in
theorem threeClean_remaining_codes :
    remainingCandidates.toFinset = sixRemaining.toFinset :=
  by decide +kernel

private theorem remainingScreen (m : ℕ) (hm : m ∈ remainingCandidates) :
    m ∈ cleanCodes ∧ m ∉ triadCodes := by
  have inSix : m ∈ sixRemaining := List.mem_toFinset.mp
    (threeClean_remaining_codes ▸ (List.mem_toFinset.mpr hm : m ∈ remainingCandidates.toFinset))
  exact (by decide +kernel : ∀ r ∈ sixRemaining, r ∈ cleanCodes ∧ r ∉ triadCodes) m inSix
/-- The three non-928 root exclusions force the whole 928 orbit at the same time.
Those three rows leave too little excess to avoid the already excluded clean orbit. -/
theorem firstFour_impossible_of_three_roots
    (no6273 : ∀ {N : Prefix}, SampleModel 4 firstFour N → maskRow 6273 ∉ N.toFinset)
    (no2092 : ∀ {N : Prefix}, SampleModel 4 firstFour N → maskRow 2092 ∉ N.toFinset)
    (no2352 : ∀ {N : Prefix}, SampleModel 4 firstFour N → maskRow 2352 ∉ N.toFinset)
    {M : Prefix} (model : SampleModel 4 firstFour M) : False := by
  have nonTriadAbsent (m : ℕ) (hm : m ∈ cleanCodes) (nr : m ∉ triadCodes) :
      maskRow m ∉ M.toFinset := by
    intro inM
    obtain ⟨r,hr,N,ok,h⟩ := sample_at_nontriad_representative model hm inM nr
    obtain rfl | rfl | rfl | rfl := (by simpa using hr :
      r = 6273 ∨ r = 2092 ∨ r = 2352 ∨ r = 1920)
    · exact no6273 ok h
    · exact no2092 ok h
    · exact no2352 ok h
    · obtain ⟨P,good,bad⟩ := firstFour_1920_implies_other_root ok h
      exact bad.elim (no6273 good) (no2352 good)
  obtain ⟨C,c3,domain,clean⟩ := firstFour_clean_root model
  have toTriad : C ⊆ triad := by
    intro T ht
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (domain ht))
    have code := (by decide +kernel : ∀ m ∈ firstFourCleanCodes, m ∈ cleanCodes) m hm
    have must : m ∈ triadCodes := by
      by_contra absent
      exact nonTriadAbsent m code absent (clean _ ht).1
    exact List.mem_toFinset.mpr (List.mem_map_of_mem must)
  have triadCount : triad.card = 3 := by decide +kernel
  have equalTriad : C = triad := eq_of_subset_of_card_le toTriad (triadCount ▸ c3)
  obtain ⟨F,fc,eq,rank,good⟩ := singleton_sample (d := 4) (by decide) (R := firstFour) (by decide +kernel) model
  have addTriad : triad ⊆ F := by
    intro T ht
    obtain ⟨inM,extraT,_⟩ := clean T (equalTriad.symm ▸ ht)
    rw [eq,Multiset.toFinset_add] at inM
    have h := (mem_union.mp inM).resolve_left (fun fixed => by
      obtain ⟨j,same⟩ := mem_fixedPrefix fixed
      exact extraT j same)
    exact Multiset.mem_toFinset.mp h
  let G := F \ triad
  have gc : G.card = 8 := by
    change (F \ triad).card = 8
    rw [card_sdiff_of_subset addTriad,fc,triadCount]
  have decomp : M = triadBase + G.val := by
    have sep : Disjoint triad G := disjoint_sdiff
    have merged : triad.val + G.val = F.val := by
      rw [Multiset.add_eq_union_iff_disjoint.mpr (disjoint_val.mpr sep),← union_val]
      exact congrArg Finset.val (union_sdiff_of_subset addTriad)
    rw [eq,← merged,triadBase,add_assoc]
  have ok : PrefixGood (triadBase + G.val) := decomp ▸ model.2.1
  have axesKeep : axes ⊆ triadBase.toFinset := by decide +kernel
  have residual : (∑ a ∈ axes, (8 - prefixCharge triadBase a)) = 6 := by decide +kernel
  have enough := count_clean triadBase G axes axesKeep ok
  rw [gc,residual] at enough
  have twoMore : 2 ≤ (G \ axes.biUnion (costly G)).card := by omega
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (G \ axes.biUnion (costly G)).card by omega)
  obtain ⟨hG,out⟩ := mem_sdiff.mp ht
  have hF := (mem_sdiff.mp hG).1
  obtain ⟨m,hm,rfl⟩ := rankMask_complete (rank T hF).1
  have inM : maskRow m ∈ M.toFinset := by
    rw [decomp,Multiset.toFinset_add]
    exact mem_union_right _ (Multiset.mem_toFinset.mpr hG)
  have seedEq : rowsOfMasks seedCodes = triadBase := by decide +kernel
  have fresh : m ∉ seedCodes := by
    intro h
    have old : maskRow m ∈ (rowsOfMasks seedCodes).toFinset := by
      simpa [rowsOfMasks] using List.mem_map_of_mem (f := maskRow) h
    rw [seedEq,triadBase,Multiset.toFinset_add] at old
    rcases mem_union.mp old with fixed | inTriad
    · obtain ⟨j,same⟩ := mem_fixedPrefix fixed
      exact (rank _ hF).2 j same
    · exact (mem_sdiff.mp hG).2 (Multiset.mem_toFinset.mp inTriad)
  have units (a : ℕ) (ha : a ∈ axesCodes) : fastRank (a &&& m) = 1 := by
    have inAxes : maskRow a ∈ axes := List.mem_toFinset.mpr (List.mem_map_of_mem ha)
    have protectedMem : maskRow a ∈ M.toFinset := by
      rw [decomp,Multiset.toFinset_add]
      exact mem_union_left _ (axesKeep inAxes)
    have pos := card_pos.mpr (model.2.1.2.1 _ protectedMem _ inM)
    have zero : ¬ 0 < rowExcess (maskRow a) (maskRow m) := fun h =>
      out (mem_biUnion.mpr ⟨_,inAxes,mem_filter.mpr ⟨hG,h⟩⟩)
    unfold rowExcess at zero
    rw [fastRank_eq,maskRank_eq,maskRow_and]
    omega
  have inside : rowsOfMasks (m :: seedCodes) ≤ M := by
    have one : ({maskRow m} : Finset Mask) ⊆ G := singleton_subset_iff.mpr hG
    rw [decomp,← seedEq]
    calc _ = rowsOfMasks seedCodes + ({maskRow m} : Finset Mask).val := by
           change (maskRow m ::ₘ rowsOfMasks seedCodes) = rowsOfMasks seedCodes + (maskRow m ::ₘ 0)
           rw [add_comm,Multiset.cons_add,zero_add]
         _ ≤ _ := add_le_add_right (Finset.val_le_iff.mpr one) _
  have bounded : ∀ r ∈ m :: seedCodes, r < 2^15 := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact (by decide +kernel : ∀ r ∈ chooseMasks (List.finRange 15) 4, r < 2^15) _ hm
    · exact (by decide +kernel : ∀ r ∈ seedCodes, r < 2^15) _ h
  have tested : fastRowTest (m :: seedCodes) = true := by
    rw [fastRowTest_eq,rowTest]
    exact Bool.and_eq_true_iff.mpr ⟨numericPrefixCheck_of_sample model inside,
      numericTripleCheck_of_sample model inside bounded⟩
  have screened : m ∈ remainingCandidates := List.mem_filter.mpr ⟨hm,by
    have noMember : seedCodes.contains m = false := Bool.eq_false_iff.mpr
      (fun h => fresh (List.contains_iff_mem.mp h))
    simp only [noMember,Bool.not_false,Bool.true_and,Bool.and_eq_true, tested, and_true,
      List.all_eq_true,beq_iff_eq]
    exact units⟩
  obtain ⟨cleanCode,notTriad⟩ := remainingScreen m screened
  exact nonTriadAbsent m cleanCode notTriad inM

#print axioms threeClean_remaining_codes
#print axioms firstFour_impossible_of_three_roots
end CoverForty.TwentySample
