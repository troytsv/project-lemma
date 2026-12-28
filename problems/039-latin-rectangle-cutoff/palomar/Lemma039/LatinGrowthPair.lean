module

public import Lemma039.SelectionSpec
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace LatinGrowth

/-- Between the two rounded widths the height error is strictly less than one. -/
theorem pair_error (k n : ℕ) {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1)
    (hlo : ⌊(k : ℝ) / a⌋₊ ≤ n) (hhi : n ≤ ⌈(k : ℝ) / a⌉₊) :
    |(k : ℝ) - a * n| < 1 := by
  have hp : 0 < a := by linarith only [ha]
  have h₁ : (n : ℝ) - 1 < (k : ℝ) / a := by
    have hn : (n : ℝ) ≤ ⌈(k : ℝ) / a⌉₊ := by exact_mod_cast hhi
    linarith only [hn, Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg k) hp.le)]
  have h₂ : (k : ℝ) / a < (n : ℝ) + 1 := by
    have hn : (⌊(k : ℝ) / a⌋₊ : ℝ) ≤ n := by exact_mod_cast hlo
    linarith only [hn, Nat.lt_floor_add_one ((k : ℝ) / a)]
  refine abs_lt.mpr ⟨?_, ?_⟩
  · linarith only [ha1, (lt_div_iff₀ hp).mp h₁]
  · linarith only [ha1, (div_lt_iff₀ hp).mp h₂]

/-- The two widths recover a common height. Rounding the class count before
scaling by r adds at most r columns to either width. -/
theorem pair (b r : ℕ) {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) :
    let C := ⌈(b : ℝ) / a⌉₊
    let N := C * r
    let k := b * r
    let nF := ⌈(k : ℝ) / a⌉₊
    let nC := ⌊(k : ℝ) / a⌋₊
    k ≤ nC ∧ nC ≤ nF ∧ nF ≤ nC + 1 ∧ nF ≤ N ∧ N ≤ nC + r ∧
      ⌊a * (nF : ℝ)⌋₊ = k ∧ ⌈a * (nC : ℝ)⌉₊ = k := by
  intro C N k nF nC
  have hp : 0 < a := by linarith only [ha]
  have hN : (N : ℝ) = (C : ℝ) * r := Nat.cast_mul C r
  have hs : (k : ℝ) / a = (b : ℝ) / a * r := by
    change ((b * r : ℕ) : ℝ) / a = (b : ℝ) / a * r
    rw [Nat.cast_mul, div_mul_eq_mul_div]
  have hcf : nC ≤ nF := Nat.floor_le_ceil ((k : ℝ) / a)
  refine ⟨?_, hcf, Nat.ceil_le_floor_add_one ((k : ℝ) / a), ?_, ?_, ?_, ?_⟩
  · exact Nat.le_floor ((le_div_iff₀ hp).mpr
      (mul_le_of_le_one_right (Nat.cast_nonneg k) ha1.le))
  · apply Nat.ceil_le.mpr
    rw [hs, hN]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil ((b : ℝ) / a)) (Nat.cast_nonneg r)
  · have hc : (C : ℝ) ≤ (b : ℝ) / a + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg b) hp.le)).le
    have ht : (k : ℝ) / a < (nC : ℝ) + 1 := Nat.lt_floor_add_one _
    have hh : (N : ℝ) < (nC : ℝ) + r + 1 := calc
      (N : ℝ) = (C : ℝ) * r := hN
      _ ≤ ((b : ℝ) / a + 1) * r := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg r)
      _ = (k : ℝ) / a + r := by rw [add_mul, one_mul, hs]
      _ < (nC : ℝ) + r + 1 := by linarith only [ht]
    exact Nat.le_of_lt_succ (show N < nC + r + 1 by exact_mod_cast hh)
  · refine (Nat.floor_eq_iff (mul_nonneg hp.le (Nat.cast_nonneg nF))).mpr ⟨?_, ?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ hp).mp (Nat.le_ceil ((k : ℝ) / a))
    · linarith only [(abs_lt.mp (pair_error k nF ha ha1 hcf le_rfl)).1]
  · refine le_antisymm (Nat.ceil_le.mpr ?_) ?_
    · rw [mul_comm]
      exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hp.le))
    · have hh : (k : ℝ) < (⌈a * (nC : ℝ)⌉₊ : ℝ) + 1 := by
        linarith only [(abs_lt.mp (pair_error k nC ha ha1 le_rfl hcf)).2,
          Nat.le_ceil (a * (nC : ℝ))]
      exact Nat.le_of_lt_succ (show k < ⌈a * (nC : ℝ)⌉₊ + 1 by exact_mod_cast hh)

end LatinGrowth
