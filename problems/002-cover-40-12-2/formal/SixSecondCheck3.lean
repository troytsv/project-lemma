import SixSecondData
namespace CoverForty.SixSecond
open SixPacking
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked12 : ∀ t : Fin 16, let i := 12*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked13 : ∀ t : Fin 16, let i := 13*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked14 : ∀ t : Fin 16, let i := 14*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked15 : ∀ t : Fin 16, let i := 15*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
end CoverForty.SixSecond
