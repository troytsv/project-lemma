import SixThirdData
namespace CoverForty.SixThird
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked5 : ∀ t : Fin 8, let i := 5*8+t.val
    i < 61 → (program i).Valid terminal actions state i := by decide +kernel
end CoverForty.SixThird
