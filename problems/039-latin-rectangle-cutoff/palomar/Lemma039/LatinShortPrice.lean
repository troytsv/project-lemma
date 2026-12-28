module

public import Lemma039.LatinShortEnergy
public import Lemma039.LatinRepairRate

@[expose] public section

open LatinGrid LatinRectangle LatinRepair
noncomputable section
namespace LatinShort
variable {N n k m p t w : ℕ} {D : Finset (Fin N)} {K C ε v : ℝ}

/-- The coefficient of the sampling error has just one N/n factor. -/
theorem raw_price (P : Layout k N) (e : Enum D n)
    (hk : 0 < k) (hn : 0 < n) (hm : 0 < m) (hp : 0 < p)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (A : (m:ℝ)*p*moment P ≤ K*N*((N-1:ℕ):ℝ)*((N-2:ℕ):ℝ))
    (balanced : (N:ℝ)*loss P D ≤ C^2*D.card*energy P)
    (budget : (D.card:ℝ)*K ≤ (m:ℝ)*p*ε^2) :
    (raw (shrink P e):ℝ)/n^3 ≤
      ((N:ℝ)/n)^2 * ((raw P:ℝ)/N^3) + C/2*((N:ℝ)/n)*((k:ℝ)/n)*ε := by
  have hN : 0 < N := by have := sizes e; omega
  have h := raw_loss P e (by positivity : (0:ℝ) ≤ 3*C*k*N*ε)
    (loss_bound P hk hN hm hp hK A balanced budget)
  calc
    _ ≤ ((n:ℝ)/N * (6 * (raw P:ℝ)) + (n:ℝ)*(3*C*k*N*ε))/6/n^3 :=
      div_le_div_of_nonneg_right ((le_div_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
        (by linarith only [h])) (by positivity)
    _ = _ := by field_simp; ring

/-- A convenient budget at most half a period of deletions. -/
theorem half_period (s m p : ℕ) {K ε : ℝ} (hs : 2*s ≤ p) (h : K ≤ 2*(m:ℝ)*ε^2) :
    (s:ℝ)*K ≤ (m:ℝ)*p*ε^2 := by
  have hp : 2*(s:ℝ) ≤ p := by exact_mod_cast hs
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (m:ℝ)*ε^2)]

theorem paid_repair (P : Layout k n) (R : Rectangle k n) (good : Good P R t w)
    (hk : k ≤ n) (hn : 0 < n) (ht : t^2 ≤ 4*n) (hv : 0 ≤ v) (hw : (w:ℝ)^2 ≤ v^2*n) :
    (imbalance R:ℝ)/n^3 ≤ (raw P:ℝ)/n^3 + (160*v^2 + 12*v) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (abs_le.mp good.2.2).2
  push_cast at h
  have b := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^3)
  rw [sub_div] at b
  exact sub_le_iff_le_add'.mp (b.trans (tolerance hk hn ht hv hw))

end LatinShort
end
