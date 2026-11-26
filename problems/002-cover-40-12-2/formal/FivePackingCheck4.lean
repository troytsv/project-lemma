import FivePackingData
namespace CoverForty.FivePacking.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked32 : ∀ t : Fin 32, let i := 32*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked33 : ∀ t : Fin 32, let i := 33*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked34 : ∀ t : Fin 32, let i := 34*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked35 : ∀ t : Fin 32, let i := 35*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked36 : ∀ t : Fin 32, let i := 36*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked37 : ∀ t : Fin 32, let i := 37*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked38 : ∀ t : Fin 32, let i := 38*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked39 : ∀ t : Fin 32, let i := 39*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

end CoverForty.FivePacking.Exact
