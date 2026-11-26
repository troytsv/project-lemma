import SixFirstRoot
import SixFirstChecked
import SixFirstLeaf0
import SixFirstLeaf1
import SixFirstLeaf2
import SixFirstLeaf3
import SixPackingPhysical

namespace CoverForty.SixFirst

open Finset Incidence SixPacking BranchPrice
open FivePacking (support)

private theorem terminal_refuted (i : ℕ) : ¬ State codes 8 (terminal i) [] := by
  by_cases h : i < 15
  · have cases : ∀ k : Fin 15, ¬ State codes 8 (terminal k.val) [] := by
      intro k
      fin_cases k
      · exact leaf0
      · exact leaf1
      · exact leaf2
      · exact leaf3
      · exact leaf4
      · exact leaf5
      · exact leaf6
      · exact leaf7
      · exact leaf8
      · exact leaf9
      · exact leaf10
      · exact leaf11
      · exact leaf12
      · exact leaf13
      · exact leaf14
    exact cases ⟨i,h⟩
  · have size : terminals.size = 15 := by decide
    have empty : terminal i = [] := by
      unfold terminal
      rw [Array.getElem?_eq_none (by omega)]
      rfl
    rintro ⟨F,_,_,sub,sz⟩
    rw [empty] at sub
    have zero : F.card ≤ 0 := by simpa [support] using card_le_card sub
    omega

set_option maxRecDepth 100000 in
private theorem root_eq : state 492 = ⟨[],rootPool⟩ := by decide +kernel

theorem exclude_if_complete {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 6 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core codes j = T) : False := by
  have no := program_sound codes 8 terminal_refuted actions state program actions_good checked 492 (by decide)
  rw [root_eq] at no
  exact no (root_state full cov slots realizes all)

theorem exclude {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 6 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (exactSix : (ElevenCore.doubledTypes B).card = 6) : False := by
  apply exclude_if_complete full cov slots realizes
  exact labels_complete codes (by decide +kernel)
    (by unfold Function.Injective; decide +kernel) slots realizes exactSix

#print axioms exclude

end CoverForty.SixFirst
