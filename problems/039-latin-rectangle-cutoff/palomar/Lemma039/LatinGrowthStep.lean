module

public import Lemma039.LatinDiscDyadic
public import Lemma039.Overload
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

noncomputable section
namespace LatinGrowth

/-- The repair scale is fixed by the prime parameter before choosing a deletion. -/
def step (p : ℕ) : ℕ := (Nat.log 2 p + 2) * ⌈Real.sqrt p⌉₊

theorem step_size {p : ℕ} (hp : 5 ≤ p) :
    LatinDisc.levels p * Real.sqrt p ≤ (step p : ℝ) ∧
    (step p : ℝ) ≤ 2 * LatinDisc.levels p * Real.sqrt p := by
  have hL : 0 ≤ LatinDisc.levels p := le_trans (by norm_num) (LatinDisc.levels_ge p)
  have hr : 1 ≤ Real.sqrt p :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
  have hc : (⌈Real.sqrt p⌉₊ : ℝ) ≤ 2 * Real.sqrt p := by
    refine (Nat.ceil_lt_add_one (Real.sqrt_nonneg (p : ℝ))).le.trans ?_
    linarith only [hr]
  have hs : (step p : ℝ) = LatinDisc.levels p * (⌈Real.sqrt p⌉₊ : ℝ) := by
    simp only [step, LatinDisc.levels, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [hs]
  exact ⟨mul_le_mul_of_nonneg_left (Nat.le_ceil _) hL,
    (mul_le_mul_of_nonneg_left hc hL).trans_eq (by ring)⟩

/-- Both bounds apply at either rounded width. The variance parameter is separate. -/
theorem step_scale (q : ℕ) {m p n : ℕ} (hm : 2 ≤ m) (hp : 5 ≤ p)
    (small : m^96 ≤ p) (hn : m^2*p ≤ 8*n) (upper : n ≤ m^2*p) :
    n ≤ (step p)^4 ∧ (LatinGrid.width q (step p) : ℝ) / Real.sqrt n ≤
      2^21 * (q : ℝ)^2 * LatinDisc.levels p / (m : ℝ) := by
  obtain ⟨lo,hi⟩ := step_size hp
  have hL : 1 ≤ LatinDisc.levels p := le_trans (by norm_num) (LatinDisc.levels_ge p)
  have hm0 : 0 < m := by omega
  constructor
  · have hmp : m^2 ≤ p := (Nat.pow_le_pow_right hm0 (by decide : 2 ≤ 96)).trans small
    have hr : Real.sqrt p ≤ (step p : ℝ) :=
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL).trans lo
    have hs : p ≤ (step p)^2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
      rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h
      exact_mod_cast h
    calc
      n ≤ m^2*p := upper
      _ ≤ p*p := Nat.mul_le_mul_right p hmp
      _ = p^2 := (sq p).symm
      _ ≤ ((step p)^2)^2 := Nat.pow_le_pow_left hs 2
      _ = (step p)^4 := by rw [← pow_mul]
  · have hn0 : 0 < n := by
      have hpos : 0 < m^2*p := Nat.mul_pos (pow_pos hm0 _) (by omega)
      omega
    have hr : (m : ℝ) * Real.sqrt p ≤ 4 * Real.sqrt n := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      have hh : (m : ℝ)^2 * (p : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast hn
      linarith only [hh, Nat.cast_nonneg (α := ℝ) n]
    have hw : (LatinGrid.width q (step p) : ℝ) = 262144 * (q : ℝ)^2 * step p := by
      simp only [LatinGrid.width, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_le_div_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn0)) (Nat.cast_pos.mpr hm0), hw]
    calc
      _ ≤ 262144 * (q : ℝ)^2 * (2 * LatinDisc.levels p * Real.sqrt p) * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity))
          (Nat.cast_nonneg _)
      _ = (524288 * (q : ℝ)^2 * LatinDisc.levels p) * (m * Real.sqrt p) := by ring
      _ ≤ (524288 * (q : ℝ)^2 * LatinDisc.levels p) * (4 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hr (mul_nonneg (by positivity) (zero_le_one.trans hL))
      _ = _ := by ring

end LatinGrowth
