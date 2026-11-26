import FivePackingData
namespace CoverForty.FivePacking.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked0 : ∀ t : Fin 32, let i := 0*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked1 : ∀ t : Fin 32, let i := 1*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked2 : ∀ t : Fin 32, let i := 2*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked3 : ∀ t : Fin 32, let i := 3*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked4 : ∀ t : Fin 32, let i := 4*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked5 : ∀ t : Fin 32, let i := 5*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked6 : ∀ t : Fin 32, let i := 6*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked7 : ∀ t : Fin 32, let i := 7*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

end CoverForty.FivePacking.Exact
