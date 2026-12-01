import Problem011

/-! The rational rate from a shifted finite cap estimate. -/

open LatinRectangle
namespace LatinTail

def ShiftedFiniteBound : Prop :=
  ∀ (n h k : ℕ) (L : Rectangle 2 n), n ≤ 2*h → h ≤ n →
    center 2 n ≤ (h : ℚ)+k →
    let m : ℚ := ((n-h : ℕ) : ℚ)
    (n : ℚ)^3-n-4*n*((n : ℚ)+1)+2*(m^3-m)-12*m*(k : ℚ)^2 ≤ 12*imbalance L

theorem two_row_shifted_eventual (finite : ShiftedFiniteBound) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : Rectangle 2 n,
      (2999/32400 - ε) * (n : ℚ)^3 ≤ imbalance L := by
  obtain ⟨q, hq⟩ := exists_nat_gt (10/ε)
  refine ⟨q+1, ?_⟩
  intro n hn L
  let m : ℕ := 13*n/30
  let h : ℕ := n-m
  let k : ℕ := n/10+2
  have hh : n ≤ 2*h := by dsimp [h, m]; omega
  have hhn : h ≤ n := Nat.sub_le _ _
  have hnm : n-h = m := by dsimp [h, m]; omega
  have hm0 : 30*(m : ℚ) ≤ 13*(n : ℚ) := by
    exact_mod_cast (show 30*m ≤ 13*n by dsimp [m]; omega)
  have hm1 : 13*(n : ℚ) ≤ 30*(m : ℚ)+30 := by
    exact_mod_cast (show 13*n ≤ 30*m+30 by dsimp [m]; omega)
  have hk0 : (n : ℚ)+10 ≤ 10*(k : ℚ) := by
    exact_mod_cast (show n+10 ≤ 10*k by dsimp [k]; omega)
  have hk1 : 10*(k : ℚ) ≤ (n : ℚ)+20 := by
    exact_mod_cast (show 10*k ≤ n+20 by dsimp [k]; omega)
  have hsum : (h : ℚ)+(m : ℚ) = n := by
    exact_mod_cast (show h+m = n by dsimp [h, m]; omega)
  have hcap : center 2 n ≤ (h : ℚ)+k := by
    unfold center
    push_cast
    linarith
  have hb := finite n h k L hh hhn hcap
  dsimp only at hb
  rw [hnm] at hb
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : (n : ℚ) ≤ (n : ℚ)^2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hn1 (show (0 : ℚ) ≤ n by positivity)
  let v : ℚ := 13*(n : ℚ)/30
  have hmv : (m : ℚ) ≤ v := by dsimp [v]; linarith
  have hvr : v ≤ (n : ℚ) := by dsimp [v]; linarith
  have hvr2 : v^2 ≤ (n : ℚ)^2 := by gcongr
  have hvmul := mul_le_mul (hmv.trans hvr) hvr (show 0 ≤ v by dsimp [v]; positivity)
    (show (0 : ℚ) ≤ n by positivity)
  have hm2 : (m : ℚ)^2 ≤ (n : ℚ)^2 := by gcongr; exact_mod_cast hmv.trans hvr
  have hcub : v^3-(m : ℚ)^3 ≤ 3*(n : ℚ)^2 := by
    calc
      _ = (v-m)*(v^2+v*m+(m : ℚ)^2) := by ring
      _ ≤ 1*(v^2+v*m+(m : ℚ)^2) := by
        apply mul_le_mul_of_nonneg_right (by dsimp [v]; linarith)
        positivity
      _ ≤ _ := by nlinarith
  have hk2 : (k : ℚ)^2 ≤ ((n : ℚ)/10+2)^2 := by gcongr; linarith
  have hcost : (m : ℚ)*(k : ℚ)^2 ≤ v*((n : ℚ)/10+2)^2 :=
    mul_le_mul hmv hk2 (sq_nonneg _) (hmv.trans' (by positivity))
  have herror : 12*v*((n : ℚ)/10+2)^2 - 12*v*((n : ℚ)/10)^2 ≤ 30*(n : ℚ)^2 := by
    dsimp [v]
    nlinarith
  have hlo : (2999/2700 : ℚ)*(n : ℚ)^3 - 100*(n : ℚ)^2 ≤ 12*imbalance L := by
    dsimp [v] at hcub hcost herror
    nlinarith [show (m : ℚ) ≤ n from hmv.trans hvr]
  have hqn : (q : ℚ) ≤ n := by exact_mod_cast (show q ≤ n by omega)
  have herr := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp (hq.trans_le hqn)).le
    (sq_nonneg (n : ℚ))
  nlinarith

end LatinTail
