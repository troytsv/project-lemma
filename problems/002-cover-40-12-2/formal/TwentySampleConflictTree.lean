import TwentySampleConflictCache
import TwentySampleHintTree

namespace CoverForty.TwentySample.ConflictCache
open Finset ColorTree

def rejectIndex (table : Array Cell) (q : List Nat) (i : Nat) := hits table i (bits q)

theorem indexed_complete (table : Array Cell) (k : Nat) (pool : List Nat)
    (t : Tree) (h : Hints) (ok : hintCheckRead hintIndex24 (rejectIndex table) k [] pool t h = true)
    (js : List Nat) (nodup : js.Nodup) (length : js.length = k) (domain : ∀ j ∈ js, j ∈ pool) :
    ∃ i, hits table i (bits js) = true := by
  by_contra missing
  let test := fun q : List Nat => q.all (js.contains ·)
  have certified (q : List Nat) (w : Nat) (hit : rejectIndex table q w = true) : test q = false := by
    apply Bool.eq_false_iff.mpr
    intro inside
    have subset : bits q &&& bits js = bits q := bits_contains.mpr
      (fun j hj => by simpa using List.all_eq_true.mp inside j hj)
    apply missing
    refine ⟨w,?_⟩
    unfold rejectIndex hits at hit
    unfold hits
    cases e : table[w]? with
    | none => simp [e] at hit
    | some c =>
      simp only [e,beq_iff_eq] at hit ⊢
      calc
        c.mask &&& bits js = (c.mask &&& bits q) &&& bits js := by rw [hit]
        _ = c.mask &&& bits q := by rw [Nat.and_assoc,subset]
        _ = c.mask := hit
  have verified := hintCheckRead_to_sparse hintIndex24 certified _ _ _ _ _ ok
  apply sparseSound test k [] pool t verified js.toFinset
  · exact (List.toFinset_card_of_nodup nodup).trans length
  · intro j hj
    exact domain _ (List.mem_toFinset.mp hj)
  · intro xs _ mem
    apply List.all_eq_true.mpr
    intro a ha
    simp only [List.append_nil] at ha
    simpa using List.mem_toFinset.mp (mem a ha)

#print axioms indexed_complete
end CoverForty.TwentySample.ConflictCache
