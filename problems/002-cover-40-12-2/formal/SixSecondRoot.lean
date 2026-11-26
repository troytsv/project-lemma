import SixSecondData

namespace CoverForty.SixSecond

open Finset Incidence SmallCore SixPacking GradedPrice

private theorem shape : ∀ j, (core codes j).card = 4 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem base_slots :
    base codes = (univ : Finset (Fin 6 × Bool)).val.map (fun t => core codes t.1) :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pool_checked :
    ∀ m ∈ chooseMasks (List.finRange 15) 4, RootTest codes rootPool m := by decide +kernel

theorem root_state {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (slots : Fin 6 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core codes j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core codes j = T) :
    State codes 8 [] rootPool :=
  root_possible codes (by decide) shape base_slots pool_checked full cov slots realizes all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_actions : ∀ i : Fin 20, actionGood codes (actions i.val) := by
  decide +kernel

theorem actions_good (i : ℕ) : actionGood codes (actions i) := by
  by_cases inRange : i < 20
  · exact checked_actions ⟨i,inRange⟩
  · have bounds : permutations.size ≤ i := by
      have eq : permutations.size = 20 := by decide
      omega
    have e : actions i = id := by
      unfold actions
      rw [Array.getElem?_eq_none bounds]
      rfl
    rw [e]
    decide +kernel

#print axioms root_state
#print axioms actions_good

end CoverForty.SixSecond
