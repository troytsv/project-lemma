module

public import Lemma039.LatinQuickUnordered
public import Lemma039.LatinGrowthRetained

@[expose] public section

open Finset
noncomputable section
namespace LatinActual

/-- Price the deletion with its actual cardinality and the moment of the
    original layout. The sampling term vanishes when no label is removed. -/
theorem priced {k N n : ℕ} {D : Finset (Fin N)}
    (P : LatinGrid.Layout k N) (e : LatinShort.Enum D n)
    (hk : 0 < k) (hn : 0 < n) (hN : 3 ≤ N)
    (bal : (N:ℝ)*LatinShort.loss P D ≤ 20*D.card*LatinShort.energy P) :
    (LatinGrid.raw (LatinShort.shrink P e):ℝ)/(n:ℝ)^3 ≤
      ((N:ℝ)/n)^2 * (LatinGrowth.rawScore P +
        3*((k:ℝ)/n)*Real.sqrt (N-n:ℕ)*Real.sqrt (LatinGrowth.moment P)) := by
  have sz := LatinShort.sizes e
  have card : D.card = N - n := by omega
  have hm := LatinGrowth.moment_nonneg P hN
  have pair : LatinQuick.pairEnergy P = LatinGrowth.energy P := rfl
  have A := LatinQuick.cleared P hk hN (m := 1) (p := 1) (K := LatinGrowth.moment P)
    (by
      rw [Nat.cast_one, one_mul, one_mul, pair]
      exact (LatinGrowth.energy_moment P hk hN).le)
  have mass : 0 ≤ LatinShort.energy P :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have enough : (N:ℝ)*LatinShort.loss P D ≤ (5:ℝ)^2*D.card*LatinShort.energy P :=
    bal.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (20:ℝ) ≤ 5^2)
        (Nat.cast_nonneg _)) mass)
  have pay := LatinShort.raw_price P e hk hn (by decide : 0 < (1:ℕ)) (by decide : 0 < (1:ℕ))
    hm (by norm_num : (0:ℝ) ≤ 5)
    (by positivity : 0 ≤ Real.sqrt (N-n:ℕ)*Real.sqrt (LatinGrowth.moment P))
    A enough (by
      apply le_of_eq
      rw [card, Nat.cast_one, one_mul, one_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt hm])
  have ratio : (1:ℝ) ≤ (N:ℝ)/n := by
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)), one_mul]
    exact_mod_cast (show n ≤ N by omega)
  have factor : 5/2*((N:ℝ)/n) ≤ 3*((N:ℝ)/n)^2 := by
    rw [sq]
    exact mul_le_mul (by norm_num) (le_mul_of_one_le_right (by positivity) ratio)
      (by positivity) (by norm_num)
  apply pay.trans
  rw [mul_add]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ 3*((N:ℝ)/n)^2*((k:ℝ)/n) *
        (Real.sqrt (N-n:ℕ)*Real.sqrt (LatinGrowth.moment P)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right factor (by positivity))
        (by positivity)
    _ = _ := by ring

end LatinActual
end
