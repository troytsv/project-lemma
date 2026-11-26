import TwentySampleRelabel
import TwentySampleCuts

/-! The clean extras in the first four-double marking, up to relabeling. -/
namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice GradedPrice

def cleanRepresentatives : List ℕ := [6273,2092,2352,928,1920]

/-- Four-block masks meeting each double once and the singleton at least once,
apart from the fixed singleton and three clean masks rejected by light-column cuts. -/
def cleanCodes : List ℕ :=
  (chooseMasks (List.finRange 15) 4).filter fun m =>
    m &&& 170 != 0 && [212,263,537,1121].all (fun r => maskRank (m &&& r) == 1) &&
      !([170,424,674,1162] : List ℕ).contains m

private structure OrbitWitness where
  source : ℕ
  target : ℕ
  columns : Block → Block
  lines : Fin 5 → Fin 5

private def witnesses : List OrbitWitness :=
  [⟨928,928,![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],![0,1,2,3,4]⟩,
   ⟨1416,928,![0,1,2,5,6,3,4,7,8,10,9,11,12,13,14],![0,1,3,2,4]⟩,
   ⟨1666,928,![0,5,6,1,2,3,4,7,10,8,9,11,12,13,14],![0,3,1,2,4]⟩,
   ⟨1920,1920,![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],![0,1,2,3,4]⟩,
   ⟨2092,2092,![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],![0,1,2,3,4]⟩,
   ⟨2098,2092,![0,3,4,1,2,5,6,7,9,8,10,11,12,13,14],![0,2,1,3,4]⟩,
   ⟨2122,2092,![0,3,4,5,6,1,2,7,9,10,8,11,12,13,14],![0,2,3,1,4]⟩,
   ⟨2352,2352,![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],![0,1,2,3,4]⟩,
   ⟨2376,2352,![0,1,2,5,6,3,4,7,8,10,9,11,12,13,14],![0,1,3,2,4]⟩,
   ⟨2596,2352,![0,3,4,1,2,5,6,7,9,8,10,11,12,13,14],![0,2,1,3,4]⟩,
   ⟨2626,2352,![0,5,6,1,2,3,4,7,10,8,9,11,12,13,14],![0,3,1,2,4]⟩,
   ⟨3084,2352,![0,3,4,5,6,1,2,7,9,10,8,11,12,13,14],![0,2,3,1,4]⟩,
   ⟨3090,2352,![0,5,6,3,4,1,2,7,10,9,8,11,12,13,14],![0,3,2,1,4]⟩,
   ⟨4140,2092,![0,1,2,3,4,5,6,7,8,9,10,12,11,13,14],![0,1,2,3,4]⟩,
   ⟨4146,2092,![0,3,4,1,2,5,6,7,9,8,10,12,11,13,14],![0,2,1,3,4]⟩,
   ⟨4170,2092,![0,3,4,5,6,1,2,7,9,10,8,12,11,13,14],![0,2,3,1,4]⟩,
   ⟨4400,2352,![0,1,2,3,4,5,6,7,8,9,10,12,11,13,14],![0,1,2,3,4]⟩,
   ⟨4424,2352,![0,1,2,5,6,3,4,7,8,10,9,12,11,13,14],![0,1,3,2,4]⟩,
   ⟨4644,2352,![0,3,4,1,2,5,6,7,9,8,10,12,11,13,14],![0,2,1,3,4]⟩,
   ⟨4674,2352,![0,5,6,1,2,3,4,7,10,8,9,12,11,13,14],![0,3,1,2,4]⟩,
   ⟨5132,2352,![0,3,4,5,6,1,2,7,9,10,8,12,11,13,14],![0,2,3,1,4]⟩,
   ⟨5138,2352,![0,5,6,3,4,1,2,7,10,9,8,12,11,13,14],![0,3,2,1,4]⟩,
   ⟨6273,6273,![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],![0,1,2,3,4]⟩,
   ⟨8236,2092,![0,1,2,3,4,5,6,7,8,9,10,12,13,11,14],![0,1,2,3,4]⟩,
   ⟨8242,2092,![0,3,4,1,2,5,6,7,9,8,10,12,13,11,14],![0,2,1,3,4]⟩,
   ⟨8266,2092,![0,3,4,5,6,1,2,7,9,10,8,12,13,11,14],![0,2,3,1,4]⟩,
   ⟨8496,2352,![0,1,2,3,4,5,6,7,8,9,10,12,13,11,14],![0,1,2,3,4]⟩,
   ⟨8520,2352,![0,1,2,5,6,3,4,7,8,10,9,12,13,11,14],![0,1,3,2,4]⟩,
   ⟨8740,2352,![0,3,4,1,2,5,6,7,9,8,10,12,13,11,14],![0,2,1,3,4]⟩,
   ⟨8770,2352,![0,5,6,1,2,3,4,7,10,8,9,12,13,11,14],![0,3,1,2,4]⟩,
   ⟨9228,2352,![0,3,4,5,6,1,2,7,9,10,8,12,13,11,14],![0,2,3,1,4]⟩,
   ⟨9234,2352,![0,5,6,3,4,1,2,7,10,9,8,12,13,11,14],![0,3,2,1,4]⟩,
   ⟨10369,6273,![0,1,2,3,4,5,6,7,8,9,10,11,13,12,14],![0,1,2,3,4]⟩,
   ⟨12417,6273,![0,1,2,3,4,5,6,7,8,9,10,13,11,12,14],![0,1,2,3,4]⟩,
   ⟨16428,2092,![0,1,2,3,4,5,6,7,8,9,10,12,13,14,11],![0,1,2,3,4]⟩,
   ⟨16434,2092,![0,3,4,1,2,5,6,7,9,8,10,12,13,14,11],![0,2,1,3,4]⟩,
   ⟨16458,2092,![0,3,4,5,6,1,2,7,9,10,8,12,13,14,11],![0,2,3,1,4]⟩,
   ⟨16688,2352,![0,1,2,3,4,5,6,7,8,9,10,12,13,14,11],![0,1,2,3,4]⟩,
   ⟨16712,2352,![0,1,2,5,6,3,4,7,8,10,9,12,13,14,11],![0,1,3,2,4]⟩,
   ⟨16932,2352,![0,3,4,1,2,5,6,7,9,8,10,12,13,14,11],![0,2,1,3,4]⟩,
   ⟨16962,2352,![0,5,6,1,2,3,4,7,10,8,9,12,13,14,11],![0,3,1,2,4]⟩,
   ⟨17420,2352,![0,3,4,5,6,1,2,7,9,10,8,12,13,14,11],![0,2,3,1,4]⟩,
   ⟨17426,2352,![0,5,6,3,4,1,2,7,10,9,8,12,13,14,11],![0,3,2,1,4]⟩,
   ⟨18561,6273,![0,1,2,3,4,5,6,7,8,9,10,11,13,14,12],![0,1,2,3,4]⟩,
   ⟨20609,6273,![0,1,2,3,4,5,6,7,8,9,10,13,11,14,12],![0,1,2,3,4]⟩,
   ⟨24705,6273,![0,1,2,3,4,5,6,7,8,9,10,13,14,11,12],![0,1,2,3,4]⟩]

private theorem covers : ∀ m ∈ cleanCodes, m ∈ witnesses.map OrbitWitness.source :=
  by decide +kernel

private theorem witnesses_valid : ∀ w ∈ witnesses,
    w.target ∈ cleanRepresentatives ∧
    Function.Injective w.columns ∧ Function.Injective w.lines ∧
    (∀ j, (maskRow (firstFour j)).image w.columns = maskRow (firstFour (w.lines j))) ∧
    (∀ j, marked 4 (w.lines j) ↔ marked 4 j) ∧
    (maskRow w.source).image w.columns = maskRow w.target := by decide +kernel

theorem cleanCodes_length : cleanCodes.length = 46 := by decide +kernel

theorem clean_orbit (m : ℕ) (hm : m ∈ cleanCodes) :
    ∃ r ∈ cleanRepresentatives, ∃ (e : Equiv.Perm Block) (σ : Equiv.Perm (Fin 5)),
      (∀ j, move e (maskRow (firstFour j)) = maskRow (firstFour (σ j))) ∧
      (∀ j, marked 4 (σ j) ↔ marked 4 j) ∧ move e (maskRow m) = maskRow r := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (covers m hm)
  obtain ⟨target, ci, li, fixed, color, mapped⟩ := witnesses_valid w hw
  let e := Equiv.ofBijective w.columns (Finite.injective_iff_bijective.mp ci)
  let σ := Equiv.ofBijective w.lines (Finite.injective_iff_bijective.mp li)
  exact ⟨w.target,target,e,σ,
    fun j => by rw [move,map_eq_image]; exact fixed j, color,
    by rw [move,map_eq_image]; exact mapped⟩

theorem sample_at_clean_representative {M : Prefix} (model : SampleModel 4 firstFour M)
    {m : ℕ} (hm : m ∈ cleanCodes) (inM : maskRow m ∈ M.toFinset) :
    ∃ r ∈ cleanRepresentatives, ∃ N : Prefix,
      SampleModel 4 firstFour N ∧ maskRow r ∈ N.toFinset := by
  obtain ⟨r,hr,e,σ,fixed,color,mapped⟩ := clean_orbit m hm
  refine ⟨r,hr,M.map (move e),model_move model e σ fixed color,?_⟩
  exact mapped ▸ Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨maskRow m,Multiset.mem_toFinset.mp inM,rfl⟩)

/-- The three masks in the 928 orbit are the only clean inputs whose witness
normalizes to 928. -/
theorem sample_at_nontriad_representative {M : Prefix} (model : SampleModel 4 firstFour M)
    {m : ℕ} (hm : m ∈ cleanCodes) (inM : maskRow m ∈ M.toFinset)
    (notTriad : m ∉ ([928,1416,1666] : List ℕ)) :
    ∃ r ∈ ([6273,2092,2352,1920] : List ℕ), ∃ N : Prefix,
      SampleModel 4 firstFour N ∧ maskRow r ∈ N.toFinset := by
  obtain ⟨w,hw,same⟩ := List.mem_map.mp (covers m hm)
  obtain ⟨_,ci,li,fixed,color,mapped⟩ := witnesses_valid w hw
  have target := (by decide +kernel : ∀ w ∈ witnesses,
    w.source ∉ ([928,1416,1666] : List ℕ) → w.target ∈ ([6273,2092,2352,1920] : List ℕ))
    w hw (same ▸ notTriad)
  let e := Equiv.ofBijective w.columns (Finite.injective_iff_bijective.mp ci)
  let σ := Equiv.ofBijective w.lines (Finite.injective_iff_bijective.mp li)
  refine ⟨w.target,target,M.map (move e),model_move model e σ ?_ color,?_⟩
  · intro j
    rw [move,map_eq_image]
    exact fixed j
  · rw [← same] at inM
    have moved : move e (maskRow w.source) = maskRow w.target := by
      rw [move,map_eq_image]
      exact mapped
    exact moved ▸ Multiset.mem_toFinset.mpr
      (Multiset.mem_map.mpr ⟨maskRow w.source,Multiset.mem_toFinset.mp inM,rfl⟩)
#print axioms clean_orbit
#print axioms sample_at_clean_representative
end CoverForty.TwentySample
