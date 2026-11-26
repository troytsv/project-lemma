import FiveThirdData
namespace CoverForty.FiveThird
open SixPacking
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked240 : ∀ t : Fin 16, let i := 240*16+t.val
    i < 3877 → (program i).Valid codes 10 terminal actions state i := by decide +kernel
theorem checked241 : ∀ t : Fin 16, let i := 241*16+t.val
    i < 3877 → (program i).Valid codes 10 terminal actions state i := by decide +kernel
theorem checked242 : ∀ t : Fin 16, let i := 242*16+t.val
    i < 3877 → (program i).Valid codes 10 terminal actions state i := by decide +kernel
end CoverForty.FiveThird
