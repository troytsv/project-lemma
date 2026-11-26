import TwentySampleColorTransfer
import TwentySampleScarcity

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice GradedPrice

def markedAxes (d : ℕ) (R : Fin 5 → ℕ) : Finset Mask :=
  (univ.filter (marked d)).image (fun j => maskRow (R j))

theorem markedAxes_inside (d : ℕ) (R : Fin 5 → ℕ) :
    markedAxes d R ⊆ (fixedPrefix d R).toFinset := by
  intro T ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  simp only [fixedPrefix,Multiset.mem_toFinset,Multiset.mem_add,Multiset.mem_map]
  exact Or.inl ⟨j,by simp,rfl⟩

set_option maxRecDepth 25000 in
/-- All sixteen marked layouts have at most two residual excess units per
doubled axis in total, counting the fixed physical copies. -/
theorem markedAxes_room {d : ℕ} (ds : d ∈ ([2,3,4] : List ℕ))
    {R : Fin 5 → ℕ} (layout : R ∈ layouts d) :
    (∑ a ∈ markedAxes d R, (8 - prefixCharge (fixedPrefix d R) a)) ≤ 2*d := by
  obtain rfl | rfl | rfl := (by simpa using ds : d = 2 ∨ d = 3 ∨ d = 4)
  all_goals
    exact (by decide +kernel : ∀ r ∈ layouts _,
      (∑ a ∈ markedAxes _ r, (8 - prefixCharge (fixedPrefix _ r) a)) ≤ 2*_) R layout

/-- A distinct extra family filling the sample contains many rows meeting
every doubled axis exactly once. -/
theorem marked_clean_count {d : ℕ} (ds : d ∈ ([2,3,4] : List ℕ))
    {R : Fin 5 → ℕ} (layout : R ∈ layouts d)
    {F : Finset Mask} (size : F.card = 15-d)
    (good : PrefixGood (fixedPrefix d R + F.val)) :
    ∃ C : Finset Mask, 15 - 3*d ≤ C.card ∧ C ⊆ F ∧
      ∀ T ∈ C, ∀ a ∈ markedAxes d R, (a ∩ T).card = 1 := by
  let C := F \ (markedAxes d R).biUnion (costly F)
  have n := count_clean (fixedPrefix d R) F (markedAxes d R) (markedAxes_inside d R) good
  change F.card ≤ C.card + _ at n
  have room := markedAxes_room ds layout
  refine ⟨C,by omega,sdiff_subset,?_⟩
  intro T ht a ha
  obtain ⟨inF,out⟩ := mem_sdiff.mp ht
  have hit := good.2.1 a (by rw [Multiset.toFinset_add]; exact mem_union_left _ (markedAxes_inside d R ha))
    T (by rw [Multiset.toFinset_add]; exact mem_union_right _ (Multiset.mem_toFinset.mpr inF))
  have positive := card_pos.mpr hit
  have zero : ¬ 0 < rowExcess a T := fun h =>
    out (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨inF,h⟩⟩)
  unfold rowExcess at zero
  omega

def markedCleanCode (d : ℕ) (R : Fin 5 → ℕ) (m : ℕ) : Prop :=
  ∀ j, marked d j → maskRank (R j &&& m) = 1

instance (d : ℕ) (R : Fin 5 → ℕ) (m : ℕ) : Decidable (markedCleanCode d R m) := by
  unfold markedCleanCode
  infer_instance

/-- Keep every numeric extra, the exact physical multiset, and the number
of clean candidates in a single witness for the symmetry reduction. -/
theorem marked_clean_numeric {d : ℕ} (ds : d ∈ ([2,3,4] : List ℕ))
    {R : Fin 5 → ℕ} (layout : R ∈ layouts d) {M : Prefix} (model : SampleModel d R M) :
    ∃ S : Finset ℕ, S.card = 15-d ∧ S ⊆ rankFourCodes.toFinset ∧
      Set.InjOn maskRow (S : Set ℕ) ∧ (∀ m ∈ S, extra R (maskRow m)) ∧
      M = rowsOfMasks (numericFixedCodes d R) + S.val.map maskRow ∧
      15 - 3*d ≤ (S.filter (markedCleanCode d R)).card := by
  classical
  obtain ⟨S,sc,domain,injective,fresh,exactRows⟩ := numeric_domain ds layout model
  refine ⟨S,sc,domain,injective,fresh,exactRows,?_⟩
  let F := S.image maskRow
  have fc : F.card = 15-d := by
    change (S.image maskRow).card = _
    rw [card_image_of_injOn injective,sc]
  have eq : M = fixedPrefix d R + F.val := by
    rw [show F.val = S.val.map maskRow from image_val_of_injOn injective]
    exact (rowsOfMasks_numericFixedCodes d R) ▸ exactRows
  obtain ⟨C,enough,sub,clean⟩ := marked_clean_count ds layout fc (eq ▸ model.2.1)
  let U := S.filter (markedCleanCode d R)
  have subset : C ⊆ U.image maskRow := by
    intro T hT
    obtain ⟨m,hm,rfl⟩ := mem_image.mp (sub hT)
    refine mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,?_⟩,rfl⟩
    intro j hj
    rw [maskRank_eq,maskRow_and]
    exact clean _ hT _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hj⟩))
  exact enough.trans ((card_le_card subset).trans card_image_le)

#print axioms markedAxes_room
#print axioms marked_clean_count
#print axioms marked_clean_numeric
end CoverForty.TwentySample
