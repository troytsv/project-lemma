module

public import Lemma039.LatinGrowthCoefficients

@[expose] public section

open LatinPhase LatinCalibration
noncomputable section
namespace LatinGrowth

theorem range_bounds {m p : ℕ} (hm : 2 ≤ m) (hp : 5 ≤ p) (band : m^96 ≤ p) :
    2^24*(m:ℝ)^10 ≤ width p ∧ (m:ℝ)^96 ≤ 2*width p := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ m := le_trans (by norm_num) h2
  have b : (m:ℝ)^96 ≤ p := by exact_mod_cast band
  have b' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have g : (m:ℝ)^96 ≤ 2*width p := by unfold width; linarith only [b,b']
  refine ⟨?_,g⟩
  have t := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 25)
    (by positivity : (0:ℝ) ≤ (m:ℝ)^10)
  rw [← pow_add] at t
  linarith only [t.trans (pow_le_pow_right₀ h1 (by decide : 25+10 ≤ 96)), g]

theorem root_range {x d : ℝ} (hd : 0 ≤ d) (b : x^96 ≤ 4*d) :
    x^48 ≤ 2*Real.sqrt d := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,mul_pow,Real.sq_sqrt hd]
  norm_num
  exact b

theorem coarse_population {x d F U l : ℝ} (hx : 1 ≤ x) (hd : 0 < d) (hl : 0 ≤ l)
    (b : x^96 ≤ 2*d) (f : F ≤ 2^24*x^9) (u0 : 0 ≤ U) (u : U ≤ 2^19*x^10) :
    (7000*F*U^3*l^3/Real.sqrt d) * x^9 ≤ 2^95*l^3 := by
  have pos := zero_lt_one.trans_le hx
  have sq := root_range hd.le (b.trans (by linarith))
  have hU := pow_le_pow_left₀ u0 u 3
  have prod := mul_le_mul f hU (by positivity) (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos_of_pos hd)]
  calc
    _ = 7000 * (F*U^3) * l^3 * x^9 := by ring
    _ ≤ 7000 * ((2^24*x^9)*(2^19*x^10)^3) * l^3 * x^9 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left prod (by norm_num)) (by positivity)) (by positivity)
    _ = (7000 * 2^81 * x^48) * l^3 := by ring
    _ ≤ (2^94 * (2*Real.sqrt d)) * l^3 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num) sq (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

theorem coarse_drift {x n k D : ℝ} (hx : 1 ≤ x) (hn : 1 ≤ n) (hk : k ≤ n)
    (b : x^96 ≤ 4*n) (hD : D ≤ 2^20*x^12) :
    (D*Real.sqrt k*(n-1)/n^2) * x^9 ≤ 2^21 := by
  have xp := zero_lt_one.trans_le hx
  have np := zero_lt_one.trans_le hn
  have sq := (pow_le_pow_right₀ hx (by decide : 21 ≤ 48)).trans (root_range np.le b)
  have small : D*x^9 ≤ 2^21*Real.sqrt n :=
    calc
      _ ≤ (2^20*x^12)*x^9 := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = 2^20*x^21 := by ring
      _ ≤ 2^20*(2*Real.sqrt n) := mul_le_mul_of_nonneg_left sq (by positivity)
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < n^2)]
  calc
    _ = D*x^9 * Real.sqrt k * (n-1) := by ring
    _ ≤ 2^21*Real.sqrt n * Real.sqrt n * n := by
      exact mul_le_mul (mul_le_mul small (Real.sqrt_le_sqrt hk)
        (by positivity) (by positivity)) (by linarith) (sub_nonneg.mpr hn) (by positivity)
    _ = _ := by rw [mul_assoc (2^21:ℝ),Real.mul_self_sqrt np.le]; ring

theorem pay {x d n k F U D l B₀ a : ℝ}
    (hx : 1 ≤ x) (hd : 0 < d) (hn : 1 ≤ n) (hk : k ≤ n)
    (hl : 1 ≤ l) (b : x^96 ≤ 2*d) (dn : d ≤ 2*n) (hb : B₀ ≤ x^2)
    (f : F ≤ 2^24*x^9) (u0 : 0 ≤ U) (u : U ≤ 2^19*x^10) (hD : D ≤ 2^20*x^12) :
    a + 7000*F*U^3*l^3/Real.sqrt d + B₀/d + D*Real.sqrt k*(n-1)/n^2 ≤
      a + 2^96*l^3/x^9 := by
  have p := coarse_population hx hd (zero_le_one.trans hl) b f u0 u
  have r := coarse_drift hx hn hk (b.trans (by linarith only [dn])) hD
  have xp := zero_lt_one.trans_le hx
  have c : B₀/d*x^9 ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^9)).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ hx (by decide : 2+9 ≤ 96)).trans b
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < x^9)]
  linarith only [p,r,c,one_le_pow₀ (n:=3) hl]

end LatinGrowth
end
