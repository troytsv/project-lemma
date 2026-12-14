module

public import Latin011.TailSum
public import Latin011.TailBound

@[expose] public section

/-! Finite and eventual lower bounds on Li–Ganesh imbalance for every two-row Latin rectangle. -/
open LatinRectangle
namespace LatinTail

theorem two_row_finite {n : ℕ} (hn : 2 ≤ n) (L : Rectangle 2 n) :
    let m : ℚ := ((n-2)/3 : ℕ)
    (n : ℚ)^3-n-4*n*((n : ℚ)+1) + 2*(m^3-m) ≤ 12*imbalance L := by
  let m : ℕ := (n-2)/3
  let h : ℕ := n-m
  have hh : 2*(n+1) ≤ 3*h := by dsimp [h,m]; omega
  have cap : center 2 n ≤ h := by
    unfold center
    push_cast
    linarith [show (2:ℚ)*(n+1) ≤ 3*h by exact_mod_cast hh]
  have a := physical_tail L h cap
  have b := tail_total (L.pos 1) h
  have hem : n-h=m := by dsimp [h,m]; omega
  rw [hem] at b
  have c := LatinMedian.cutEnergy_lower n
  unfold center at a
  push_cast at a
  change (n : ℚ)^3-n-4*n*((n:ℚ)+1)+2*((m:ℚ)^3-m) ≤ _
  linarith

theorem two_row_eventual (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : Rectangle 2 n,
      (29/324 - ε) * (n : ℚ)^3 ≤ imbalance L := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2/ε)
  refine ⟨q+2, ?_⟩
  intro n hn L
  have hn2 : 2 ≤ n := by omega
  let m : ℕ := (n-2)/3
  have h0 : 3*(m:ℚ) ≤ n := by exact_mod_cast (show 3*m ≤ n by dsimp [m]; omega)
  have h1 : (n:ℚ) ≤ 3*m+4 := by exact_mod_cast (show n ≤ 3*m+4 by dsimp [m]; omega)
  have sqle : (3*(m:ℚ))^2 ≤ (n:ℚ)^2 := by gcongr
  have prodle := mul_le_mul_of_nonneg_left h0 (show (0:ℚ) ≤ n by positivity)
  have hcub : (n:ℚ)^3-(3*(m:ℚ))^3 ≤ 12*(n:ℚ)^2 := by
    calc
      _ = ((n:ℚ)-3*m)*(n^2+n*(3*m)+(3*(m:ℚ))^2) := by ring
      _ ≤ 4*(n^2+n*(3*m)+(3*(m:ℚ))^2) := by
        apply mul_le_mul_of_nonneg_right (by linarith); positivity
      _ ≤ _ := by nlinarith
  have hz : (n : ℚ) ≤ (n:ℚ)^2 := by
    have hnq : (2:ℚ) ≤ n := by exact_mod_cast hn2
    nlinarith [sq_nonneg ((n:ℚ)-1)]
  have hb := two_row_finite hn2 L
  change (n:ℚ)^3-n-4*n*((n:ℚ)+1)+2*((m:ℚ)^3-m) ≤ _ at hb
  have lo : 29*(n:ℚ)^3-648*(n:ℚ)^2 ≤ 324*imbalance L := by linarith
  have hnt : (q:ℚ) ≤ n := by exact_mod_cast (show q≤n by omega)
  have hcost := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp (hq.trans_le hnt)).le
    (sq_nonneg (n:ℚ))
  nlinarith

end LatinTail
