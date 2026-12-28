module

public import Lemma039.LatinGrowthSlope

@[expose] public section

open LatinPhase LatinCalibration
noncomputable section
namespace LatinGrowth

def scaled (m p N n : ℕ) (E : Type) [Fintype E] :=
  slope m p E * (N:ℝ) / n

theorem scaled_eq (E : Type) [Fintype E] [Nonempty E] (m p n : ℕ) :
    scaled m p (full (Fintype.card E) p) n E =
      (height m p:ℝ)/n*(1+eps p*lipK E) := by
  have cp : 0 < (Fintype.card E:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold scaled slope LatinRef.rate LatinRef.slope height full
  rw [Nat.cast_mul, Nat.cast_mul]
  by_cases h : n = 0
  · simp [h]
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast h
  field_simp

theorem min_columns {m p k n : ℕ} (hm : 2 ≤ m) (hp : 5 ≤ p) (b : m^2*p ≤ 8*k)
    (kn : k ≤ n) : m ≤ n := by
  have t : 10*m ≤ m^2*p :=
    calc
      _ = (m*2)*5 := by ring
      _ ≤ m^2*p := by rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hp
  omega

theorem after_rounding (E : Type) [Fintype E] [Nonempty E] {m p n N : ℕ}
    [Fact p.Prime] {a : ℝ} (hm : 2 ≤ m) (hp : 5 ≤ p) (small : m^96 ≤ p)
    (ha : 1/2 ≤ a) (ha' : a < 1) (hc : Fintype.card E ≤ 2*m^2)
    (hN : N = full (Fintype.card E) p)
    (v : Sizes a m p (height m p) N)
    (hn : forCeil (height m p) a ≤ n) (hn' : n ≤ forFloor (height m p) a) :
    0 ≤ scaled m p N n E ∧
    scaled m p N n E ≤ a+1/n+256/(m:ℝ)^43 ∧
    scaled m p N n E ≤ a+257 * loss m p := by
  have kn := v.le.trans hn
  have mn := min_columns hm hp v.high kn
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have np : (0:ℝ) < n := mp.trans_le (by exact_mod_cast mn)
  obtain ⟨nonneg,prof,_⟩ := profile_price E hm hp small hc
  have kr : (height m p:ℝ)/n ≤ 1 := (div_le_one np).mpr (by exact_mod_cast kn)
  have err := (abs_lt.mp (pair_error _ _ ha ha' hn hn')).2
  have kr' : (height m p:ℝ)/n ≤ a+1/n := by
    rw [div_le_iff₀ np,add_mul,div_mul_cancel₀ _ np.ne']
    linarith only [err]
  rw [hN, scaled_eq]
  have kn0 : (0:ℝ) ≤ (height m p:ℝ)/n := by positivity
  have upper : (height m p:ℝ)/n*(1+eps p*lipK E) ≤ a+1/n+256/(m:ℝ)^43 := by
    rw [mul_add,mul_one]
    exact add_le_add kr' ((mul_le_of_le_one_left nonneg kr).trans prof)
  refine ⟨mul_nonneg kn0 (add_nonneg zero_le_one nonneg),upper,upper.trans ?_⟩
  have iv := (loss_dominates hm p).1
  have h1 : (1:ℝ)/n ≤ loss m p :=
    (one_div_le_one_div_of_le mp (by exact_mod_cast mn)).trans iv
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h2 : (256:ℝ)/(m:ℝ)^43 ≤ 256*loss m p := by
    rw [show (256:ℝ)/(m:ℝ)^43 = 256 * (1/(m:ℝ)^43) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (one_div_le_one_div_of_le mp (by simpa using
      (pow_le_pow_right₀ m1 (by decide : 1 ≤ 43)))).trans iv
  linarith only [h1,h2]

theorem choose_gap {a : ℝ} (ha : a < 1) :
    ∃ q : ℕ, 2 ≤ q ∧ (q:ℝ)*a < q-1 := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 2 (1/(1-a)))
  obtain ⟨h2,g⟩ := max_lt_iff.mp hq
  refine ⟨q, by exact_mod_cast h2.le,?_⟩
  linarith only [(div_lt_iff₀ (sub_pos.mpr ha)).mp g]

end LatinGrowth
end
