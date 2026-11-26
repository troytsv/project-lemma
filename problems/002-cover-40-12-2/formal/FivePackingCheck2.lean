import FivePackingData
namespace CoverForty.FivePacking.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked16 : ∀ t : Fin 32, let i := 16*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked17 : ∀ t : Fin 32, let i := 17*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked18 : ∀ t : Fin 32, let i := 18*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked19 : ∀ t : Fin 32, let i := 19*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked20 : ∀ t : Fin 32, let i := 20*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked21 : ∀ t : Fin 32, let i := 21*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked22 : ∀ t : Fin 32, let i := 22*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked23 : ∀ t : Fin 32, let i := 23*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

end CoverForty.FivePacking.Exact
