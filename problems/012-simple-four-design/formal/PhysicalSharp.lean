import CyclicFamily
import SharpExample

namespace Design13.Cyclic
open TripleDeck

def exampleChosen (b : Nat) : Bool :=
  NearDesign13.starters.contains ((List.range 13).foldl (fun m s => min m (translate b s)) b)

private def batch (i : Nat) := ((subsets 13 6).drop (i * 64)).take 64

private def rotOK (b : Nat) := (List.range 13).all (fun s =>
  exampleChosen (translate b s) == exampleChosen b)

section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem batch_cover : (List.range 27).flatMap batch = subsets 13 6 := by decide +kernel

private theorem chunk0 : (batch 0).all rotOK = true := by decide +kernel
private theorem chunk1 : (batch 1).all rotOK = true := by decide +kernel
private theorem chunk2 : (batch 2).all rotOK = true := by decide +kernel
private theorem chunk3 : (batch 3).all rotOK = true := by decide +kernel
private theorem chunk4 : (batch 4).all rotOK = true := by decide +kernel
private theorem chunk5 : (batch 5).all rotOK = true := by decide +kernel
private theorem chunk6 : (batch 6).all rotOK = true := by decide +kernel
private theorem chunk7 : (batch 7).all rotOK = true := by decide +kernel
private theorem chunk8 : (batch 8).all rotOK = true := by decide +kernel
private theorem chunk9 : (batch 9).all rotOK = true := by decide +kernel
private theorem chunk10 : (batch 10).all rotOK = true := by decide +kernel
private theorem chunk11 : (batch 11).all rotOK = true := by decide +kernel
private theorem chunk12 : (batch 12).all rotOK = true := by decide +kernel
private theorem chunk13 : (batch 13).all rotOK = true := by decide +kernel
private theorem chunk14 : (batch 14).all rotOK = true := by decide +kernel
private theorem chunk15 : (batch 15).all rotOK = true := by decide +kernel
private theorem chunk16 : (batch 16).all rotOK = true := by decide +kernel
private theorem chunk17 : (batch 17).all rotOK = true := by decide +kernel
private theorem chunk18 : (batch 18).all rotOK = true := by decide +kernel
private theorem chunk19 : (batch 19).all rotOK = true := by decide +kernel
private theorem chunk20 : (batch 20).all rotOK = true := by decide +kernel
private theorem chunk21 : (batch 21).all rotOK = true := by decide +kernel
private theorem chunk22 : (batch 22).all rotOK = true := by decide +kernel
private theorem chunk23 : (batch 23).all rotOK = true := by decide +kernel
private theorem chunk24 : (batch 24).all rotOK = true := by decide +kernel
private theorem chunk25 : (batch 25).all rotOK = true := by decide +kernel
private theorem chunk26 : (batch 26).all rotOK = true := by decide +kernel

private theorem batches_checked : (List.range 27).all (fun i => (batch i).all rotOK) = true := by
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26].all (fun i => (batch i).all rotOK) = true
  simp only [List.all_cons, List.all_nil, chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, Bool.true_and]

theorem example_invariant : invariant exampleChosen := by
  intro b hb s hs
  rw [← batch_cover] at hb
  obtain ⟨i, hi, hbi⟩ := List.mem_flatMap.mp hb
  have ht := List.all_eq_true.mp batches_checked i hi
  have hr : rotOK b = true := List.all_eq_true.mp ht b hbi
  exact beq_iff_eq.mp (List.all_eq_true.mp hr s hs)

end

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
