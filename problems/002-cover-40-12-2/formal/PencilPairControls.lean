import PencilPairCensus

namespace CoverForty.PencilRows.Controls
open Finset

private def seven : Finset Word :=
  {![0,0,0,0],![0,0,1,1],![0,1,0,2],![0,1,2,1],![1,0,2,2],![1,1,0,1],![1,1,1,0]}

private def eight : Finset Word :=
  {![0,0,0,0],![0,0,1,1],![0,1,0,2],![0,1,2,1],![0,2,1,2],![1,0,2,2],![1,1,1,0],![1,2,0,1]}

private def feasible (W : Finset Word) : Prop :=
  (fun _ => (0 : Fin 3)) ∈ W ∧
  (∀ x ∈ W, ∀ y ∈ W, x ≠ y →
    (univ.filter fun i => x i = y i).card ∈ ([1,2] : List Nat)) ∧
  (W.filter (fun x => (univ.filter fun i => x i = 0).card = 2)).card ≤ 2

private instance (W : Finset Word) : Decidable (feasible W) := by unfold feasible; infer_instance

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem seven_attained : seven.card = 7 ∧ feasible seven ∧ (pairCovers seven true).card = 2 := by
  decide +kernel

theorem eight_attained : eight.card = 8 ∧ feasible eight ∧ (pairCovers eight false).card = 1 := by
  decide +kernel

end CoverForty.PencilRows.Controls
