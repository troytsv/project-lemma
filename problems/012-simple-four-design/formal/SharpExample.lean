import CyclicGap
import NearDesign

namespace Design13.Cyclic
open TripleDeck

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem example_starters : NearDesign13.starters.length = 22 ∧ NearDesign13.starters.Nodup ∧
    NearDesign13.starters.all (fun b => b ∈ representatives 6) = true := by decide +kernel

theorem six_attained : error rows (count (developed NearDesign13.starters)) = 6 := by decide +kernel

/-- The minimum strictly positive squared orbit error among simple
    22-orbit selections is exactly six. -/
theorem least_positive :
    (∃ ss : List Nat, ss.length = 22 ∧ ss.Nodup ∧ (∀ b ∈ ss, b ∈ representatives 6) ∧
      error rows (count (developed ss)) = 6) ∧
    (∀ ss : List Nat, ss.length = 22 → ss.Nodup → (∀ b ∈ ss, b ∈ representatives 6) →
      0 < error rows (count (developed ss)) → 6 ≤ error rows (count (developed ss))) := by
  constructor
  · refine ⟨NearDesign13.starters, example_starters.1, example_starters.2.1, ?_, six_attained⟩
    intro b hb
    simpa using List.all_eq_true.mp example_starters.2.2 b hb
  · intro ss hs _ hm hp
    rcases cyclic_gap ss hm hs with zero | bound
    · omega
    · exact bound

#print axioms least_positive
end Design13.Cyclic
