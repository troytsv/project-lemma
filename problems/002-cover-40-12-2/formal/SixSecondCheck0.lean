import SixSecondData
namespace CoverForty.SixSecond
open SixPacking
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked0 : ∀ t : Fin 16, let i := 0*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked1 : ∀ t : Fin 16, let i := 1*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked2 : ∀ t : Fin 16, let i := 2*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
theorem checked3 : ∀ t : Fin 16, let i := 3*16+t.val
    i < 1153 → (program i).Valid codes 8 terminal actions state i := by decide +kernel
end CoverForty.SixSecond
