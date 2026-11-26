import FiveFourthRoot
import FiveFourthChecked

namespace CoverForty.FiveFourth
open Incidence SixPacking
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exclude {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (slots : Fin 5 × Bool ↪ Point) (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (count : (ElevenCore.doubledTypes B).card = 5) : False := by
  have noLast (k : ℕ) : ¬ State codes 10 (terminal k) [] := by
    have empty : terminal k = [] := by simp [terminal,terminals]
    rw [empty]
    exact no_empty_packing codes (by decide)
  have root : state 7350 = ⟨[],rootPool⟩ := by decide +kernel
  have no := program_sound codes 10 noLast actions state program actions_good checked 7350 (by decide)
  rw [root] at no
  exact no (root_state full cov slots realizes count)
#print axioms exclude
end CoverForty.FiveFourth
