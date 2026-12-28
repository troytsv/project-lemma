module

public import Lemma039.PrimeWidths

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinGrowth

def ratio (m : ℕ) : ℝ := (B m : ℝ) / (m:ℝ)^2

def classes (m : ℕ) (a : ℝ) : ℕ := ⌈(B m : ℝ)/a⌉₊

def charge (m C : ℕ) : ℝ :=
  2*(B m : ℝ)*((C-m^2 : ℕ) : ℝ)/(3*(C:ℝ)^2)

/-- The only role of the support is the exact primitive proportion. -/
theorem ratio_pow (M j : ℕ) (hM : 2 ≤ M) (hj : 0 < j) :
    ratio (M^j) = ratio M := by
  have mp : 0 < M := by omega
  have hp : 0 < M^j := by positivity
  unfold ratio
  rw [B_product hp,B_product mp,Nat.primeFactors_pow M hj.ne',
    mul_div_cancel_left₀ _ (by positivity),mul_div_cancel_left₀ _ (by positivity)]

theorem classes_bounds (m : ℕ) (hm : 2 ≤ m) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a < 1) :
    B m < classes m a ∧ classes m a ≤ 2*m^2 ∧
    ((m:ℝ)^2*ratio m = (B m:ℝ)) := by
  have mp : 0 < m := by omega
  have bp : (0:ℝ) < B m := by exact_mod_cast B_pos mp
  have ap : 0 < a := by linarith only [ha]
  have b : (B m : ℝ) < (m:ℝ)^2 := by exact_mod_cast LatinSelect.primitive_lt hm
  refine ⟨?_,?_,?_⟩
  · have c : (B m : ℝ) < (classes m a:ℝ) := by
      apply lt_of_lt_of_le _ (Nat.le_ceil _)
      exact (lt_div_iff₀ ap).mpr (mul_lt_of_lt_one_right bp ha')
    exact_mod_cast c
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ ap,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    linarith only [b,mul_le_mul_of_nonneg_left ha (sq_nonneg (m:ℝ))]
  · unfold ratio
    field_simp

theorem classes_le_iff (m : ℕ) (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a) :
    classes m a ≤ m^2 ↔ ratio m ≤ a := by
  have mp : 0 < m := by omega
  rw [classes,Nat.ceil_le,div_le_iff₀ ha,ratio,div_le_iff₀ (by positivity : (0:ℝ) < (m:ℝ)^2),
    Nat.cast_pow,mul_comm a]

theorem charge_zero (m : ℕ) (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a)
    (le : ratio m ≤ a) : charge m (classes m a) = 0 := by
  simp [charge,Nat.sub_eq_zero_of_le ((classes_le_iff m hm ha).mpr le)]

theorem need_copy (m : ℕ) (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a)
    (gt : a < ratio m) : m^2 < classes m a ∧ 0 < charge m (classes m a) := by
  have h := lt_of_not_ge (mt (classes_le_iff m hm ha).mp gt.not_ge)
  have d := Nat.sub_pos_of_lt h
  have hp := B_pos (show 0 < m by omega)
  have cp : 0 < classes m a := lt_of_le_of_lt (Nat.zero_le _) h
  unfold charge
  exact ⟨h, by positivity⟩

private theorem alias_arithmetic {a b C R : ℝ} (ha : 0 < a)
    (hr : 0 < R) (hc : R ≤ C) (lo : b/a ≤ C) (hi : C ≤ b/a + 1) :
    2*b*(C-R)/(3*C^2) ≤ 2/3 * (max (b/R-a) 0 + a/R) := by
  have cp := hr.trans_le hc
  have h1 : b/C ≤ a := (div_le_iff₀ cp).mpr (by rw [mul_comm]; exact (div_le_iff₀ ha).mp lo)
  have h2 : a*(C-R) ≤ b-a*R+a := by
    have := (le_div_iff₀ ha).mp (show C-1 ≤ b/a by linarith only [hi])
    linarith only [this]
  have dd := sub_nonneg.mpr hc
  have h3 := div_le_div_of_nonneg_left (mul_nonneg ha.le dd) hr hc
  calc
    _ = 2/3 * ((b/C)*(C-R)/C) := by ring
    _ ≤ 2/3 * (a*(C-R)/C) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 dd) cp.le) (by norm_num)
    _ ≤ 2/3 * ((b-a*R+a)/R) := mul_le_mul_of_nonneg_left
      (h3.trans (div_le_div_of_nonneg_right h2 hr.le)) (by norm_num)
    _ = 2/3 * (b/R-a+a/R) := by
      rw [add_div,sub_div,mul_div_cancel_right₀ _ hr.ne']
    _ ≤ _ := by linarith only [le_max_left (b/R-a) (0:ℝ)]

theorem charge_bound (m : ℕ) (hm : 2 ≤ m) {a : ℝ} (ha : 0 < a) :
    charge m (classes m a) ≤ 2/3 * (max (ratio m - a) 0 + a/(m:ℝ)^2) := by
  have mp : 0 < m := by omega
  by_cases low : ratio m ≤ a
  · rw [charge_zero m hm ha low]
    have h := le_max_right (ratio m-a) (0:ℝ)
    positivity
  have le := (need_copy m hm ha (lt_of_not_ge low)).1.le
  have hr : (m:ℝ)^2 ≤ classes m a := by exact_mod_cast le
  rw [charge,Nat.cast_sub le,Nat.cast_pow]
  exact alias_arithmetic ha (by positivity) hr (Nat.le_ceil _)
    (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) ha.le)).le

end LatinGrowth
end
