import TwentySamplePool
import TwentySampleNumeric

namespace CoverForty.TwentySample
open Finset Incidence SmallCore BranchPrice GradedPrice

/-- Fixed rows in numeric form, counting a separate entry for each marked copy. -/
def numericFixedCodes (d : ℕ) (R : Fin 5 → ℕ) : List ℕ :=
  (List.finRange 5).map R ++ ((List.finRange 5).filter (fun j => decide (marked d j))).map R

theorem rowsOfMasks_numericFixedCodes (d : ℕ) (R : Fin 5 → ℕ) :
    rowsOfMasks (numericFixedCodes d R) = fixedPrefix d R := by
  have full : ((List.finRange 5 : List (Fin 5)) : Multiset (Fin 5)) = univ.val :=
    by decide +kernel
  simp only [rowsOfMasks, numericFixedCodes, fixedPrefix, List.map_append, List.map_map,
    filter_val, Function.comp_def]
  rw [← full]
  rfl

/-- A physical sample yields exactly the requisite number of admissible, distinct numeric extras. -/
theorem numeric_domain {d : ℕ} (ds : d ∈ ([2,3,4] : List ℕ)) {R : Fin 5 → ℕ}
    (mem : R ∈ layouts d) {M : Prefix} (model : SampleModel d R M) :
    ∃ S : Finset ℕ,
      S.card = 15 - d ∧ S ⊆ (chooseMasks (List.finRange 15) 4).toFinset ∧
      Set.InjOn maskRow (S : Set ℕ) ∧ (∀ m ∈ S, extra R (maskRow m)) ∧
      M = rowsOfMasks (numericFixedCodes d R) + S.val.map maskRow := by
  obtain ⟨F, fc, eq, rank, _⟩ := singleton_sample ds mem model
  have coded (T : ↥F) := rankMask_complete (rank T.val T.property).1
  choose f dom decoded using coded
  let e : ↥F ↪ ℕ := ⟨f, fun x y h =>
    Subtype.ext ((decoded x).symm.trans ((congrArg maskRow h).trans (decoded y)))⟩
  let S := F.attach.map e
  have preimage {m : ℕ} (hm : m ∈ S) :
      ∃ T : ↥F, f T = m := by
    obtain ⟨T, _, eqT⟩ := Finset.mem_map.mp hm
    exact ⟨T, eqT⟩
  refine ⟨S, by simp [S, fc], ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨T, rfl⟩ := preimage hm
    exact List.mem_toFinset.mpr (dom T)
  · intro a ha b hb same
    obtain ⟨U, rfl⟩ := preimage ha
    obtain ⟨V, rfl⟩ := preimage hb
    rw [decoded, decoded] at same
    exact congrArg f (Subtype.ext same)
  · intro m hm
    obtain ⟨T, rfl⟩ := preimage hm
    rw [decoded]
    exact (rank T.val T.property).2
  · have mapped : S.val.map maskRow = F.val := by
      simp only [S, Finset.map_val, Multiset.map_map, Finset.attach_val]
      rw [show (maskRow ∘ e : ↥F → Mask) = Subtype.val from funext decoded]
      exact Multiset.attach_map_val _
    rw [eq, rowsOfMasks_numericFixedCodes, mapped]

/-- Every numeric subpopulation of the selected extras passes the prefix check with the fixed rows. -/
theorem numeric_fixed_prefix_check {d : ℕ} {R : Fin 5 → ℕ} {M : Prefix}
    (model : SampleModel d R M) {S : Finset ℕ}
    (exactRows : M = rowsOfMasks (numericFixedCodes d R) + S.val.map maskRow)
    {extras : List ℕ} (inside : (extras : Multiset ℕ) ≤ S.val) :
    numericPrefixCheck (numericFixedCodes d R ++ extras) = true := by
  apply numericPrefixCheck_of_sample model
  rw [exactRows]
  simp only [rowsOfMasks, List.map_append, ← Multiset.coe_add]
  exact add_le_add_right (Multiset.map_le_map inside) _

#print axioms numeric_domain
#print axioms numeric_fixed_prefix_check
end CoverForty.TwentySample
