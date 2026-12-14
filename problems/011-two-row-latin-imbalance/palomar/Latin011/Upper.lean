module

public import Latin011.Lift
public import Latin011.BlockSum

@[expose] public section

open scoped BigOperators
open Finset LatinLift LatinRectangle LatinBlocks
namespace LatinTail

private theorem raw_envelope (q : ℕ) :
    3*rawOrdered q ≤ 512*(q:ℚ)^3+10*q := by
  have h0 : totalCost perm9 0 = 174 := by decide +kernel
  have h1 : totalCost perm9 1 = 164 := by decide +kernel
  have e (i j : Fin 9) (x y : Fin q) : |rawDist q i j x y - 6*q| =
      kernel (indexDiff i j) (indexDiff (perm9 i) (perm9 j)) q ((x.val:ℚ)-y.val) := by
    unfold kernel rawDist indexDiff
    push_cast
    ring_nf
  unfold rawOrdered
  simp_rw [e, sum_comm (s := (univ : Finset (Fin 9))) (t := (univ : Finset (Fin q)))]
  exact all_offsets perm9 q h0 h1

theorem construction_bound (m : ℕ) (hm : 0 < m) :
    ∃ L : Rectangle 2 (9*(2*m)), imbalance L ≤
      (256/2187:ℚ)*(9*(2*(m:ℚ)))^3 + 2*(9*(2*(m:ℚ)))^2 := by
  obtain ⟨L,hl⟩ := lift_bound m
  have hr := raw_envelope (2*m)
  push_cast at hl hr
  have hpos : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hs : (m:ℚ) ≤ (m:ℚ)^2 := by nlinarith [sq_nonneg ((m:ℚ)-1)]
  exact ⟨L, by nlinarith⟩

theorem two_row_upper_frequently (ε : ℚ) (hε : 0 < ε) (B : ℕ) :
    ∃ n ≥ B, ∃ L : Rectangle 2 n, imbalance L ≤ (256/2187+ε)*(n:ℚ)^3 := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2/ε)
  let m := a+B+1
  obtain ⟨L,h⟩ := construction_bound m (by dsimp [m]; omega)
  let n := 9*(2*m)
  have hn : B ≤ n := by dsimp [n,m]; omega
  refine ⟨n,hn,L,?_⟩
  have han : (a:ℚ) ≤ n := by exact_mod_cast (show a≤n by dsimp [n,m]; omega)
  have cost := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp (ha.trans_le han)).le
    (sq_nonneg (n:ℚ))
  have hnq : (n:ℚ) = 9*(2*(m:ℚ)) := by dsimp [n]; push_cast; rfl
  rw [← hnq] at h
  nlinarith

end LatinTail
