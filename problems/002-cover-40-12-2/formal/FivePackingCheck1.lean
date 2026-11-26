import FivePackingData
namespace CoverForty.FivePacking.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked8 : ∀ t : Fin 32, let i := 8*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked9 : ∀ t : Fin 32, let i := 9*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked10 : ∀ t : Fin 32, let i := 10*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked11 : ∀ t : Fin 32, let i := 11*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked12 : ∀ t : Fin 32, let i := 12*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked13 : ∀ t : Fin 32, let i := 13*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked14 : ∀ t : Fin 32, let i := 14*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked15 : ∀ t : Fin 32, let i := 15*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

end CoverForty.FivePacking.Exact
