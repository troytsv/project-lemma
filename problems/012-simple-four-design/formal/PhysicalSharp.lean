import CyclicFamily
import SharpExample

namespace Design13.Cyclic
open TripleDeck

def exampleChosen (b : Nat) : Bool :=
  NearDesign13.starters.contains ((List.range 13).foldl (fun m s => min m (translate b s)) b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem example_invariant : invariant exampleChosen := by
  have h : (subsets 13 6).all (fun b => (List.range 13).all (fun s =>
      exampleChosen (translate b s) == exampleChosen b)) = true := by decide +kernel
  intro b hb s hs
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h b hb) s hs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem example_physical : (physical exampleChosen).length = 286 ∧
    error rows (count (physical exampleChosen)) = 6 := by
  have hp := physical_perm exampleChosen example_invariant
  have he : ((representatives 6).filter exampleChosen).Perm NearDesign13.starters := by
    decide +kernel
  have hb := he.flatMap_right (f := orbit)
  have hperm : (physical exampleChosen).Perm (developed NearDesign13.starters) := hp.trans hb
  constructor
  · rw [hperm.length_eq, developed_length, example_starters.1]
  · rw [perm_error hperm, six_attained]

theorem sharp_physical :
    (∃ chosen : Nat → Bool, invariant chosen ∧ (physical chosen).length = 286 ∧
      error rows (count (physical chosen)) = 6) ∧
    (∀ chosen : Nat → Bool, invariant chosen → (physical chosen).length = 286 →
      0 < error rows (count (physical chosen)) → 6 ≤ error rows (count (physical chosen))) := by
  constructor
  · exact ⟨exampleChosen, example_invariant, example_physical⟩
  · intro chosen hc hs hp
    rcases physical_gap chosen hc hs with hz | h
    · omega
    · exact h

#print axioms sharp_physical
end Design13.Cyclic
