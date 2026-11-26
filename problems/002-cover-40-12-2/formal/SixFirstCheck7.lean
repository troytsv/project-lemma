import SixFirstData
namespace CoverForty.SixFirst
open SixPacking
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked28 : ∀ t : Fin 16, let i := 28*16+t.val
    i < 493 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked29 : ∀ t : Fin 16, let i := 29*16+t.val
    i < 493 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked30 : ∀ t : Fin 16, let i := 30*16+t.val
    i < 493 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
end CoverForty.SixFirst
