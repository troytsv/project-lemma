import FivePackingData
namespace CoverForty.FivePacking.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked24 : ∀ t : Fin 32, let i := 24*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked25 : ∀ t : Fin 32, let i := 25*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked26 : ∀ t : Fin 32, let i := 26*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked27 : ∀ t : Fin 32, let i := 27*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked28 : ∀ t : Fin 32, let i := 28*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked29 : ∀ t : Fin 32, let i := 29*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked30 : ∀ t : Fin 32, let i := 30*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked31 : ∀ t : Fin 32, let i := 31*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

end CoverForty.FivePacking.Exact
