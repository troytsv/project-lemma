import RateWire

open LatinPhase LatinCalibration
noncomputable section
namespace LatinBridge

/-- Even without duplicate classes the two sufficient displacement bounds
can differ. The failed comparison is between constants, not a lower bound
on the movement of a particular entry. -/
theorem constants_four :
    B 2 = 3 ∧ LatinRef.pad (Fin 4) (marginN (Fin 4)) = 7692 ∧
    spread (Fin 4) = 2235927/2 ∧
    LatinRef.pad (Fin 4) (marginN (Fin 4)) < spread (Fin 4) ∧
    4-1 < 4 * LatinRef.rate 2 (Fin 4) (1+1/8) ∧
    8 * LatinRef.rate 2 (Fin 4) (1+1/8) ≤ 8-1 := by
  have h : B 2 = 3 := by decide
  have he : Nat.sqrt (4-1) = 1 := (Nat.eq_sqrt.mpr (by decide)).symm
  norm_num [h,LatinRef.pad,marginN,spread,midPrice,lipK,root,LatinCalibration.scale,
    LatinRef.rate,he]

end LatinBridge
end
