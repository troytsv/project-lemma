module

public import Lemma039.LatinGrowthBand

@[expose] public section

noncomputable section
namespace LatinGrowth

/-- A single charge controls the logarithmic estimates on the entire band. -/
def loss (m p : ℕ) : ℝ := LatinDisc.levels p / Real.sqrt m

theorem loss_pos {m : ℕ} (hm : 2 ≤ m) (p : ℕ) : 0 < loss m p := by
  have h : 0 < m := by omega
  have l := zero_lt_two.trans_le (LatinDisc.levels_ge p)
  unfold loss
  positivity

theorem loss_dominates {m : ℕ} (hm : 2 ≤ m) (p : ℕ) :
    1 / (m:ℝ) ≤ loss m p ∧ LatinDisc.levels p/(m:ℝ) ≤ loss m p := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have l : 1 ≤ LatinDisc.levels p := le_trans (by norm_num) (LatinDisc.levels_ge p)
  have mp := zero_lt_one.trans_le h
  have hs : Real.sqrt m ≤ (m:ℝ) := by
    apply le_of_sq_le_sq _ mp.le
    rw [Real.sq_sqrt mp.le,sq]
    exact le_mul_of_one_le_left mp.le h
  have v := div_le_div_of_nonneg_left (zero_le_one.trans l)
    (Real.sqrt_pos_of_pos mp) hs
  exact ⟨(div_le_div_of_nonneg_right l mp.le).trans v,v⟩

theorem loss_power {m p : ℕ} (hm : 2 ≤ m) (hl : (LatinDisc.levels p)^16 ≤ (m:ℝ)) :
    loss m p ^ 4 ≤ 1/(m:ℝ) ∧ (m:ℝ)^112 * loss m p ^ 256 ≤ 1 := by
  have h : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have l : 1 ≤ LatinDisc.levels p := le_trans (by norm_num) (LatinDisc.levels_ge p)
  have e : loss m p ^ 2 = LatinDisc.levels p ^ 2 / (m:ℝ) := by
    rw [loss,div_pow,Real.sq_sqrt h.le]
  constructor
  · have x := (pow_le_pow_right₀ l (by decide : 4 ≤ 16)).trans hl
    calc
      _ = LatinDisc.levels p ^ 4 / (m:ℝ)^2 := by
        rw [show 4=2*2 by decide,pow_mul,e,div_pow,pow_mul]
      _ ≤ (m:ℝ) / (m:ℝ)^2 := div_le_div_of_nonneg_right x (by positivity)
      _ = _ := by field_simp
  · have x : (LatinDisc.levels p)^256 ≤ (m:ℝ)^16 := by
      rw [show 256 = 16*16 by decide,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hl _
    have ex : loss m p ^ 256 = (LatinDisc.levels p)^256 / (m:ℝ)^128 := by
      rw [show 256=2*128 by decide,pow_mul,e,div_pow,pow_mul]
    rw [ex,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (m:ℝ)^128),one_mul]
    exact (mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ (m:ℝ)^112)).trans_eq
      (by rw [← pow_add])

theorem rate_dominated {m p : ℕ} (hm : 2 ≤ m) (hl : (LatinDisc.levels p)^16 ≤ (m:ℝ)) :
    (2:ℝ)^96 * (LatinDisc.levels p)^3 / (m:ℝ)^9 ≤ 2^96 * loss m p := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have mp := zero_lt_one.trans_le h
  have l : 1 ≤ LatinDisc.levels p := le_trans (by norm_num) (LatinDisc.levels_ge p)
  have h3 := (pow_le_pow_right₀ l (by decide : 3 ≤ 16)).trans hl
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (loss_dominates hm p).1
  rw [div_le_div_iff₀ (by positivity) mp,one_mul]
  exact (mul_le_mul_of_nonneg_right h3 mp.le).trans
    (by rw [← sq]; exact pow_le_pow_right₀ h (by decide))

theorem loss_threshold {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ, ∀ m p : ℕ, 2 ≤ m → A ≤ m → (LatinDisc.levels p)^16 ≤ (m:ℝ) →
      loss m p < ε := by
  obtain ⟨A,hA⟩ := exists_nat_gt (1/ε^4)
  refine ⟨A,?_⟩
  intro m p hm hAm hl
  have h : 1/ε^4 < (m:ℝ) := hA.trans_le (by exact_mod_cast hAm)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have small : 1/(m:ℝ) < ε^4 := by
    rw [div_lt_iff₀ mp,mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε^4)).mp h
  exact lt_of_not_ge fun bad =>
    (not_le.mpr ((loss_power hm hl).1.trans_lt small)) (pow_le_pow_left₀ he.le bad 4)

theorem normalized_rate {m p n : ℕ} (hm : 2 ≤ m)
    (hl : (LatinDisc.levels p)^16 ≤ (m:ℝ)) (hn : n ≤ m^112)
    {score A : ℝ} (hs : 0 ≤ score) (h : score ≤ A * loss m p) :
    (n:ℝ) * score ^ 256 ≤ A^256 := by
  have ne : (n:ℝ) ≤ (m:ℝ)^112 := by exact_mod_cast hn
  refine (mul_le_mul ne (pow_le_pow_left₀ hs h 256) (by positivity) (by positivity)).trans ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (loss_power hm hl).2

end LatinGrowth
end
