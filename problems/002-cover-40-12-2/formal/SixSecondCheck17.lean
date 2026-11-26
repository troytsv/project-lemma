import SixSecondData
namespace CoverForty.SixSecond
open SixPacking
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked68 : ∀ t : Fin 16, let i := 68*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked69 : ∀ t : Fin 16, let i := 69*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked70 : ∀ t : Fin 16, let i := 70*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked71 : ∀ t : Fin 16, let i := 71*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
end CoverForty.SixSecond
