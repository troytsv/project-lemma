import FivePackingData
namespace CoverForty.FivePacking.Exact
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked40 : ∀ t : Fin 32, let i := 40*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked41 : ∀ t : Fin 32, let i := 41*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked42 : ∀ t : Fin 32, let i := 42*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked43 : ∀ t : Fin 32, let i := 43*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked44 : ∀ t : Fin 32, let i := 44*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked45 : ∀ t : Fin 32, let i := 45*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

theorem checked46 : ∀ t : Fin 32, let i := 46*32+t.val
    i < 1495 → (code i).Valid action state i := by decide +kernel

end CoverForty.FivePacking.Exact
