import FiveFourthData
import PackingFinal

namespace CoverForty.FiveFourth
open Finset Incidence SmallCore SixPacking GradedPrice
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem shape : ∀ j, (core codes j).card = 4 := by decide +kernel

private theorem base_slots :
    base codes = (univ : Finset (Fin 5 × Bool)).val.map (fun t => core codes t.1) := by decide +kernel

private theorem pool_checked :
    ∀ m ∈ chooseMasks (List.finRange 15) 4, RootTest codes rootPool m := by decide +kernel

theorem root_state {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 5 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (count : (ElevenCore.doubledTypes B).card = 5) :
    State codes 10 [] rootPool :=
  root_possible codes (by decide) shape base_slots pool_checked full cov slots realizes
    (labels_complete codes shape (by unfold Function.Injective; decide +kernel) slots realizes count)

theorem actions_good (i : ℕ) : actionGood codes (actions i) :=
  table_actions_good codes permutations 42 (by decide) (by decide +kernel)
    (by decide +kernel) i
#print axioms root_state
end CoverForty.FiveFourth
