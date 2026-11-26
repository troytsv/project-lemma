import TwentySampleColorTransfer
import TwentySampleRelabel

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice GradedPrice

/-- The preceding stages have excluded these codes in every sample of the
same marking. -/
def OrbitExcluded (d : Nat) (R : Fin 5 → Nat) (gone : List Nat) : Prop :=
  ∀ ⦃M : Prefix⦄, SampleModel d R M → ∀ m ∈ gone, maskRow m ∉ M.toFinset

theorem excluded_nil (d : Nat) (R : Fin 5 → Nat) : OrbitExcluded d R [] := by
  intro _ _ _ member
  simp at member
theorem markedFixedCodes_bounded {d : Nat} (ds : d ∈ ([2,3,4] : List Nat))
    {R : Fin 5 → Nat} (layout : R ∈ layouts d) :
    ∀ b ∈ numericFixedCodes d R, b < 2^15 := by
  obtain rfl | rfl | rfl := (by simpa using ds : d = 2 ∨ d = 3 ∨ d = 4)
  all_goals exact (by decide +kernel :
    ∀ R ∈ layouts _, ∀ b ∈ numericFixedCodes _ R, b < 2^15) R layout

/-- A rooted packing certificate may omit every mask excluded by a
previous stage, as well as masks missing the root or any fixed row. -/
theorem no_root_of_empty_after {d : Nat} (ds : d ∈ ([2,3,4] : List Nat))
    {R : Fin 5 → Nat} (layout : R ∈ layouts d) {gone : List Nat}
    (goneAbsent : OrbitExcluded d R gone) {r : Nat} (smallR : r < 2^15)
    (fresh : extra R (maskRow r)) (pool : List Nat)
    (covers : ∀ m ∈ rankFourCodes, m ≠ r → m ∉ numericFixedCodes d R → m ∉ gone →
      (∀ b ∈ r :: numericFixedCodes d R, m &&& b ≠ 0) → m ∈ pool)
    (empty : EmptyPacking (14-d) (r :: numericFixedCodes d R) pool)
    {M : Prefix} (model : SampleModel d R M) : maskRow r ∉ M.toFinset := by
  intro present
  obtain ⟨S,card,domain,_,extras,eq⟩ := numeric_domain ds layout model
  let base := numericFixedCodes d R
  have smallS (m) (hm : m ∈ S) := rankFourCodes_bounded m (List.mem_toFinset.mp (domain hm))
  have inM (m) (hm : m ∈ S) : maskRow m ∈ M.toFinset := by
    rw [eq,Multiset.mem_toFinset,Multiset.mem_add]
    exact Or.inr (Multiset.mem_map.mpr ⟨m,hm,rfl⟩)
  have rS : r ∈ S := by
    rw [eq,Multiset.mem_toFinset,Multiset.mem_add] at present
    rcases present with hb | hs
    · rw [rowsOfMasks_numericFixedCodes] at hb
      obtain ⟨j,e⟩ := mem_fixedPrefix (Multiset.mem_toFinset.mpr hb)
      exact False.elim (fresh j e)
    · obtain ⟨m,hm,e⟩ := Multiset.mem_map.mp hs
      exact FivePacking.mask_injective (smallS m hm) smallR e ▸ hm
  have restored : r ::ₘ (S.erase r).val = S.val := by
    rw [Finset.erase_val,Multiset.cons_erase rS]
  have rowsEq : rowsOfMasks (r :: base) + (S.erase r).val.map maskRow = M := by
    rw [eq]
    change (maskRow r ::ₘ rowsOfMasks base) + _ = rowsOfMasks base + _
    have mapped := congrArg (Multiset.map maskRow) restored
    rw [Multiset.map_cons] at mapped
    rw [Multiset.cons_add,add_comm (rowsOfMasks base),← Multiset.cons_add,mapped,add_comm]
  have small : ∀ a ∈ r :: base, a < 2^15 := by
    intro a ha
    rcases List.mem_cons.mp ha with e | h
    · exact e ▸ smallR
    · exact markedFixedCodes_bounded ds layout a h
  apply empty (S.erase r) _ _
    (sample_fits_tree model _ _ rowsEq.le small (fun _ h => smallS _ (mem_erase.mp h).2))
  · have size := card_erase_add_one rS
    omega
  · intro m hm
    obtain ⟨ne,mem⟩ := mem_erase.mp hm
    have unmarked : m ∉ base := by
      intro h
      have rowMember : maskRow m ∈ rowsOfMasks base := List.mem_map_of_mem h
      rw [rowsOfMasks_numericFixedCodes] at rowMember
      obtain ⟨j,e⟩ := mem_fixedPrefix (Multiset.mem_toFinset.mpr rowMember)
      exact extras m mem j e
    have newRow : m ∉ gone := fun h => goneAbsent model m h (inM m mem)
    apply covers m (List.mem_toFinset.mp (domain mem)) ne unmarked newRow
    intro b hb zero
    have rowIn : maskRow b ∈ M.toFinset := by
      rcases List.mem_cons.mp hb with rfl | h
      · exact inM _ rS
      · rw [eq,Multiset.mem_toFinset,Multiset.mem_add]
        exact Or.inl (List.mem_map_of_mem h)
    have hits := model.2.1.2.1 _ (inM _ mem) _ rowIn
    rw [← maskRow_and,zero,maskRow_zero] at hits
    exact not_nonempty_empty hits

/-- A checked coordinate permutation preserves the marking while mapping
one given code to its representative. -/
def MarkedOrbitWitness (d : Nat) (R : Fin 5 → Nat) (m r : Nat) : Prop :=
  ∃ (e : Equiv.Perm Block) (σ : Equiv.Perm (Fin 5)),
    (∀ j, move e (maskRow (R j)) = maskRow (R (σ j))) ∧
    (∀ j, marked d (σ j) ↔ marked d j) ∧ move e (maskRow m) = maskRow r

theorem orbitWitness_of_maps {d : Nat} {R : Fin 5 → Nat} {m r : Nat}
    (cols : Block → Block) (lines : Fin 5 → Fin 5)
    (ci : Function.Injective cols) (li : Function.Injective lines)
    (fix : ∀ j, (maskRow (R j)).image cols = maskRow (R (lines j)))
    (color : ∀ j, marked d (lines j) ↔ marked d j)
    (mapped : (maskRow m).image cols = maskRow r) :
    MarkedOrbitWitness d R m r := by
  let e := Equiv.ofBijective cols (Finite.injective_iff_bijective.mp ci)
  let σ := Equiv.ofBijective lines (Finite.injective_iff_bijective.mp li)
  exact ⟨e,σ,fun j => by rw [move,map_eq_image]; exact fix j,color,
    by rw [move,map_eq_image]; exact mapped⟩

theorem orbit_member_excluded {d : Nat} {R : Fin 5 → Nat} {m r : Nat}
    (witness : MarkedOrbitWitness d R m r)
    (noRoot : ∀ ⦃M : Prefix⦄, SampleModel d R M → maskRow r ∉ M.toFinset) :
    ∀ ⦃M : Prefix⦄, SampleModel d R M → maskRow m ∉ M.toFinset := by
  intro M model member
  obtain ⟨e,σ,fix,color,mapped⟩ := witness
  apply noRoot (model_move model e σ fix color)
  exact mapped ▸ Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨maskRow m,Multiset.mem_toFinset.mp member,rfl⟩)

/-- Exclusions accumulate in the original marking. Their transport never
requires the preceding exclusion list to be invariant under the witness. -/
theorem excluded_append_orbit {d : Nat} {R : Fin 5 → Nat} {gone orbit : List Nat}
    (prior : OrbitExcluded d R gone) {r : Nat}
    (noRoot : ∀ ⦃M : Prefix⦄, SampleModel d R M → maskRow r ∉ M.toFinset)
    (witness : ∀ m ∈ orbit, MarkedOrbitWitness d R m r) :
    OrbitExcluded d R (gone ++ orbit) := by
  intro M model m member
  rcases List.mem_append.mp member with old | newRow
  · exact prior model m old
  · exact orbit_member_excluded (witness m newRow) noRoot model

example (d : Nat) (R : Fin 5 → Nat) (r : Nat) : MarkedOrbitWitness d R r r :=
  orbitWitness_of_maps id id Function.injective_id Function.injective_id
    (by simp) (by simp) (by simp)

#print axioms no_root_of_empty_after
#print axioms excluded_append_orbit
end CoverForty.TwentySample
