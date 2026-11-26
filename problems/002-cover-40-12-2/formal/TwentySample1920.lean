import TwentySampleCleanOrbit
import TwentySampleCleanRoot

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice

private def conflicts (m : ℕ) : Prop :=
  maskRow m ∩ maskRow 1920 = ∅ ∨
  ∃ a ∈ maskRow m, ∃ b ∈ maskRow 1920,
    a ≠ b ∧ (maskRow m).erase a = (maskRow 1920).erase b ∧
    ((maskRow m).erase a).card = 3 ∧
    ∃ j : Fin 5, a ∈ maskRow (firstFour j) ∧ b ∈ maskRow (firstFour j)

private instance (m : ℕ) : Decidable (conflicts m) := by unfold conflicts; infer_instance

private structure Witness1920 where
  sources : List ℕ
  target : ℕ
  columns : Block → Block
  lines : Fin 5 → Fin 5

private def witnesses1920 : List Witness1920 :=
  [⟨[2352],2352,![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],![0,1,2,3,4]⟩,
   ⟨[2376],2352,![0,1,2,5,6,3,4,7,8,10,9,11,12,13,14],![0,1,3,2,4]⟩,
   ⟨[2596],2352,![0,3,4,1,2,5,6,7,9,8,10,11,12,13,14],![0,2,1,3,4]⟩,
   ⟨[2626],2352,![0,5,6,1,2,3,4,7,10,8,9,11,12,13,14],![0,3,1,2,4]⟩,
   ⟨[3084],2352,![0,3,4,5,6,1,2,7,9,10,8,11,12,13,14],![0,2,3,1,4]⟩,
   ⟨[3090],2352,![0,5,6,3,4,1,2,7,10,9,8,11,12,13,14],![0,3,2,1,4]⟩,
   ⟨[4400],2352,![0,1,2,3,4,5,6,7,8,9,10,12,11,13,14],![0,1,2,3,4]⟩,
   ⟨[4424],2352,![0,1,2,5,6,3,4,7,8,10,9,12,11,13,14],![0,1,3,2,4]⟩,
   ⟨[4644],2352,![0,3,4,1,2,5,6,7,9,8,10,12,11,13,14],![0,2,1,3,4]⟩,
   ⟨[4674],2352,![0,5,6,1,2,3,4,7,10,8,9,12,11,13,14],![0,3,1,2,4]⟩,
   ⟨[5132],2352,![0,3,4,5,6,1,2,7,9,10,8,12,11,13,14],![0,2,3,1,4]⟩,
   ⟨[5138],2352,![0,5,6,3,4,1,2,7,10,9,8,12,11,13,14],![0,3,2,1,4]⟩,
   ⟨[6273],6273,![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],![0,1,2,3,4]⟩,
   ⟨[8496],2352,![0,1,2,3,4,5,6,7,8,9,10,12,13,11,14],![0,1,2,3,4]⟩,
   ⟨[8520],2352,![0,1,2,5,6,3,4,7,8,10,9,12,13,11,14],![0,1,3,2,4]⟩,
   ⟨[8740],2352,![0,3,4,1,2,5,6,7,9,8,10,12,13,11,14],![0,2,1,3,4]⟩,
   ⟨[8770],2352,![0,5,6,1,2,3,4,7,10,8,9,12,13,11,14],![0,3,1,2,4]⟩,
   ⟨[9228],2352,![0,3,4,5,6,1,2,7,9,10,8,12,13,11,14],![0,2,3,1,4]⟩,
   ⟨[9234],2352,![0,5,6,3,4,1,2,7,10,9,8,12,13,11,14],![0,3,2,1,4]⟩,
   ⟨[10369],6273,![0,1,2,3,4,5,6,7,8,9,10,11,13,12,14],![0,1,2,3,4]⟩,
   ⟨[12417],6273,![0,1,2,3,4,5,6,7,8,9,10,13,11,12,14],![0,1,2,3,4]⟩,
   ⟨[16688],2352,![0,1,2,3,4,5,6,7,8,9,10,12,13,14,11],![0,1,2,3,4]⟩,
   ⟨[16712],2352,![0,1,2,5,6,3,4,7,8,10,9,12,13,14,11],![0,1,3,2,4]⟩,
   ⟨[16932],2352,![0,3,4,1,2,5,6,7,9,8,10,12,13,14,11],![0,2,1,3,4]⟩,
   ⟨[16962],2352,![0,5,6,1,2,3,4,7,10,8,9,12,13,14,11],![0,3,1,2,4]⟩,
   ⟨[17420],2352,![0,3,4,5,6,1,2,7,9,10,8,12,13,14,11],![0,2,3,1,4]⟩,
   ⟨[17426],2352,![0,5,6,3,4,1,2,7,10,9,8,12,13,14,11],![0,3,2,1,4]⟩,
   ⟨[18561],6273,![0,1,2,3,4,5,6,7,8,9,10,11,13,14,12],![0,1,2,3,4]⟩,
   ⟨[20609],6273,![0,1,2,3,4,5,6,7,8,9,10,13,11,14,12],![0,1,2,3,4]⟩,
   ⟨[24705],6273,![0,1,2,3,4,5,6,7,8,9,10,13,14,11,12],![0,1,2,3,4]⟩]

private theorem covers1920 : ∀ m ∈ firstFourCleanCodes,
    m = 1920 ∨ conflicts m ∨ m ∈ witnesses1920.flatMap Witness1920.sources :=
  by decide +kernel

private theorem valid1920 : ∀ w ∈ witnesses1920,
    (w.target = 6273 ∨ w.target = 2352) ∧
    Function.Injective w.columns ∧ Function.Injective w.lines ∧
    (∀ j, (maskRow (firstFour j)).image w.columns = maskRow (firstFour (w.lines j))) ∧
    (∀ j, marked 4 (w.lines j) ↔ marked 4 j) ∧
    (∀ m ∈ w.sources, (maskRow m).image w.columns = maskRow w.target) :=
  by decide +kernel

theorem firstFour_1920_implies_other_root {M : Prefix} (model : SampleModel 4 firstFour M)
    (root : maskRow 1920 ∈ M.toFinset) :
    ∃ N : Prefix, SampleModel 4 firstFour N ∧
      (maskRow 6273 ∈ N.toFinset ∨ maskRow 2352 ∈ N.toFinset) := by
  obtain ⟨C, count, pool, inside⟩ := firstFour_clean_root model
  have many : 0 < (C.erase (maskRow 1920)).card := by
    by_cases h : maskRow 1920 ∈ C
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨T, ht⟩ := card_pos.mp many
  obtain ⟨ne, ht⟩ := mem_erase.mp ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (pool ht))
  have present := (inside _ ht).1
  have fixed (j : Fin 5) : maskRow (firstFour j) ∈ M.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply Multiset.count_pos.mp
    rw [model.2.2.2.2.1 j]
    split <;> decide
  have witness : m ∈ witnesses1920.flatMap Witness1920.sources := by
    rcases covers1920 m hm with eq | bad | ready
    · exact (ne (congrArg maskRow eq)).elim
    · rcases bad with disjoint | ⟨a,ha,b,hb,sep,same,sz,j,fa,fb⟩
      · exact (not_nonempty_empty (disjoint ▸ model.2.1.2.1 _ present _ root)).elim
      · exact ((model.2.2.1 _ present _ root a ha b hb sep same sz).1 _ (fixed j) fa fb).elim
    · exact ready
  obtain ⟨w, hw, mw⟩ := List.mem_flatMap.mp witness
  obtain ⟨target, ci, li, preserve, color, goes⟩ := valid1920 w hw
  let e := Equiv.ofBijective w.columns (Finite.injective_iff_bijective.mp ci)
  let σ := Equiv.ofBijective w.lines (Finite.injective_iff_bijective.mp li)
  have preserves : ∀ j, move e (maskRow (firstFour j)) = maskRow (firstFour (σ j)) := by
    intro j
    rw [move, map_eq_image]
    exact preserve j
  have mapped : move e (maskRow m) = maskRow w.target := by
    rw [move, map_eq_image]
    exact goes m mw
  refine ⟨M.map (move e), model_move model e σ preserves color, ?_⟩
  have after : maskRow w.target ∈ (M.map (move e)).toFinset :=
    mapped ▸ Multiset.mem_toFinset.mpr
      (Multiset.mem_map.mpr ⟨maskRow m, Multiset.mem_toFinset.mp present, rfl⟩)
  exact target.elim (fun h => Or.inl (h ▸ after)) (fun h => Or.inr (h ▸ after))

#print axioms firstFour_1920_implies_other_root
end CoverForty.TwentySample
