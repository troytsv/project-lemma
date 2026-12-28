module

public import Lemma039.SumStar
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinCalibration

/-- The ceiling of the square root of the positive width, computed in naturals. -/
def mesh (p : ℕ) : ℕ := Nat.sqrt (p - 2) + 1

def eps (p : ℕ) : ℝ := 1 / (mesh p : ℝ)

private theorem mesh_pos (p : ℕ) : 0 < (mesh p : ℝ) := by
  unfold mesh
  exact_mod_cast Nat.succ_pos (Nat.sqrt (p - 2))

theorem mesh_bounds (p : ℕ) [Fact p.Prime] :
    ((mesh p : ℝ) - 1) ^ 2 < width p ∧ width p ≤ (mesh p : ℝ) ^ 2 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [mesh, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    width_nat p, show p - 1 = p - 2 + 1 by omega]
  constructor
  · exact_mod_cast Nat.sqrt_mul_sqrt_lt_succ' (p - 2)
  · exact_mod_cast Nat.succ_le_succ_sqrt' (p - 2)

theorem eps_pos (p : ℕ) : 0 < eps p :=
  one_div_pos.mpr (mesh_pos p)

theorem eps_le (p : ℕ) : eps p ≤ 1 := by
  rw [eps, div_le_iff₀ (mesh_pos p), one_mul]
  exact_mod_cast (show 1 ≤ mesh p by unfold mesh; omega)

theorem eps_sq (p : ℕ) [Fact p.Prime] : eps p ^ 2 ≤ 1 / width p := by
  rw [eps, div_pow, one_pow]
  exact one_div_le_one_div_of_le (width_pos (Fact.out : p.Prime).one_lt) (mesh_bounds p).2

theorem eps_err (p : ℕ) [Fact p.Prime] :
    |eps p ^ 2 - 1 / width p| ≤ 2 * eps p / width p := by
  have hw := width_pos (Fact.out : p.Prime).one_lt
  have hm := mesh_pos p
  rw [abs_of_nonpos (sub_nonpos.mpr (eps_sq p)), neg_sub, eps]
  field_simp
  nlinarith only [(mesh_bounds p).1]

theorem width_inv (p : ℕ) [Fact p.Prime] : 1 / width p ≤ eps p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  apply one_div_le_one_div_of_le (mesh_pos p)
  rw [width_nat p]
  have hs := Nat.sqrt_le_self (p - 2)
  exact_mod_cast (show mesh p ≤ p - 1 by unfold mesh; omega)

end LatinCalibration
end
