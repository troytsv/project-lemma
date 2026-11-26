import TwentySampleOrbitBranch
import TwentySampleMarkedClean
import TwentySampleFastTest

namespace CoverForty.TwentySample
open Finset SmallCore Incidence GradedPrice BranchPrice

structure OrbitMove where
  source : Nat
  target : Nat
  columns : Block → Block
  lines : Fin 5 → Fin 5

def OrbitMove.Valid (d : Nat) (R : Fin 5 → Nat) (w : OrbitMove) : Prop :=
  Function.Injective w.columns ∧ Function.Injective w.lines ∧
  (∀ j, (maskRow (R j)).image w.columns = maskRow (R (w.lines j))) ∧
  (∀ j, marked d (w.lines j) ↔ marked d j) ∧
  (maskRow w.source).image w.columns = maskRow w.target

instance (d R w) : Decidable (OrbitMove.Valid d R w) := by unfold OrbitMove.Valid; infer_instance

theorem OrbitMove.toWitness {d R w} (h : OrbitMove.Valid d R w) :
    MarkedOrbitWitness d R w.source w.target := by
  obtain ⟨ci,li,fix,col,mapped⟩ := h
  exact orbitWitness_of_maps w.columns w.lines ci li fix col mapped

/-- Once the earlier classes are excluded, only a target-size subset of
the remaining clean rows needs a final refutation. -/
theorem no_layout_of_clean_empty {d : Nat} (ds : d ∈ ([2,3,4] : List Nat)) {R : Fin 5 → Nat}
    (layout : R ∈ layouts d) {gone : List Nat} (prior : OrbitExcluded d R gone)
    (pool : List Nat)
    (cover : ∀ m ∈ rankFourCodes, m ∉ numericFixedCodes d R → m ∉ gone →
      markedCleanCode d R m → fastRowTest (m :: numericFixedCodes d R) = true → m ∈ pool)
    (empty : EmptyPacking (15-3*d) (numericFixedCodes d R) pool) :
    ∀ M, ¬ SampleModel d R M := by
  intro M model
  obtain ⟨S,_,domain,_,fresh,eq,count⟩ := marked_clean_numeric ds layout model
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq count
  let base := numericFixedCodes d R
  have allFit := sample_fits_tree model base S eq.symm.le (markedFixedCodes_bounded ds layout)
    (fun m hm => (by decide +kernel : ∀ r ∈ rankFourCodes, r < 2^15) m (List.mem_toFinset.mp (domain hm)))
  apply empty T size
  · intro m hm
    obtain ⟨inS,clean⟩ := mem_filter.mp (sub hm)
    have present : maskRow m ∈ M.toFinset := by
      rw [eq,Multiset.mem_toFinset,Multiset.mem_add]
      exact Or.inr (Multiset.mem_map.mpr ⟨m,inS,rfl⟩)
    apply cover m (List.mem_toFinset.mp (domain inS)) _ (fun h => prior model m h present) clean
    · rw [fastRowTest_eq]
      exact allFit [m] (by simp) (by simpa using inS)
    · intro member
      have inBase : maskRow m ∈ rowsOfMasks (numericFixedCodes d R) := List.mem_map_of_mem member
      rw [rowsOfMasks_numericFixedCodes] at inBase
      obtain ⟨j,e⟩ := mem_fixedPrefix (Multiset.mem_toFinset.mpr inBase)
      exact fresh m inS j e
  · intro L no mem
    exact allFit L no (fun x hx => (mem_filter.mp (sub (mem x hx))).1)

#print axioms no_layout_of_clean_empty
end CoverForty.TwentySample
