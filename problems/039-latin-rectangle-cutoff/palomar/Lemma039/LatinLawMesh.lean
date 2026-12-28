module

public import Lemma039.LatinEpsilon
public import Lemma039.LatinDiscUniform

@[expose] public section

open LatinCalibration LatinPhase
namespace LatinLaw

/-- The two normalizations use the same integer mesh, including width one. -/
theorem eps_eq (p : ℕ) [Fact p.Prime] : LatinCalibration.eps p = LatinDisc.epsilon p := by
  have hm : 1 ≤ mesh p := Nat.succ_pos (Nat.sqrt (p - 2))
  have hc : ⌈Real.sqrt (width p)⌉₊ = mesh p := by
    rw [Nat.ceil_eq_iff (show mesh p ≠ 0 from Nat.succ_ne_zero (Nat.sqrt (p - 2))),
      Nat.cast_sub hm, Nat.cast_one]
    exact ⟨Real.lt_sqrt_of_sq_lt (mesh_bounds p).1,
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, (mesh_bounds p).2⟩⟩
  rw [eps, LatinDisc.epsilon, hc]

end LatinLaw
