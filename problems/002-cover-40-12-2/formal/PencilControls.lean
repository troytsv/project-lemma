import PencilCross
import PencilBinarySplit

namespace CoverForty.PencilControls
open Finset

/-- The twelve-word threshold in the abstract two-symbol theorem is sharp. -/
def eleven : Finset PencilCross.Word :=
  {![0,1,0,0], ![0,1,1,1], ![0,2,0,0], ![0,2,1,1],
   ![1,0,0,1], ![1,0,1,0], ![2,0,0,1], ![2,0,1,0],
   ![0,0,2,2], ![0,0,2,0], ![0,0,0,2]}

theorem eleven_pass :
    eleven.card = 11 ∧ (∀ w ∈ eleven, ∀ v ∈ eleven, ∃ j, w j = v j) ∧
      (∀ (j : Fin 4) (a : Fin 3), (eleven.filter fun w => w j = a).card ≤ 7) ∧
      ∀ w ∈ eleven, w 0 = 0 ∨ w 1 = 0 := by decide +kernel

#print axioms eleven_pass
end CoverForty.PencilControls
