import SixSecondData
namespace CoverForty.SixSecond
open SixPacking
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked60 : ∀ t : Fin 16, let i := 60*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked61 : ∀ t : Fin 16, let i := 61*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked62 : ∀ t : Fin 16, let i := 62*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked63 : ∀ t : Fin 16, let i := 63*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
end CoverForty.SixSecond
