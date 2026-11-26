import SixSecondData
namespace CoverForty.SixSecond
open SixPacking
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked16 : ∀ t : Fin 16, let i := 16*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked17 : ∀ t : Fin 16, let i := 17*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked18 : ∀ t : Fin 16, let i := 18*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked19 : ∀ t : Fin 16, let i := 19*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
end CoverForty.SixSecond
