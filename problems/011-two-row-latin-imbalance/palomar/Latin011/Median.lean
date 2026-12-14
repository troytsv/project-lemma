module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

@[expose] public section

/-! Median sign weights, their partial sums, and exact even and odd cut energies. -/

open scoped BigOperators

namespace LatinMedian

def raw (n i : ℕ) : ℚ :=
  if 2 * i + 1 < n then 1 else if n < 2 * i + 1 then -1 else 0

def w (n : ℕ) (i : Fin n) : ℚ := raw n i.val

theorem abs_w_le_one (n : ℕ) (i : Fin n) : |w n i| ≤ 1 := by
  unfold w raw
  split
  · rw [abs_one]
  · split <;> simp

private theorem prefix_range (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.range k, raw n j) = (min k (n - k) : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    by_cases h₁ : 2 * k + 1 < n
    · rw [raw, ite_eq_left h₁, min_eq_left (show k ≤ n - k by omega),
        min_eq_left (show k + 1 ≤ n - (k + 1) by omega), Nat.cast_succ]
    · by_cases h₂ : n < 2 * k + 1
      · rw [raw, ite_eq_right h₁, ite_eq_left h₂, min_eq_right (show n - k ≤ k by omega),
          min_eq_right (show n - (k + 1) ≤ k + 1 by omega)]
        have hs : ((n - (k + 1) : ℕ) : ℚ) + 1 = ((n - k : ℕ) : ℚ) := by
          exact_mod_cast (show n - (k + 1) + 1 = n - k by omega)
        linarith
      · rw [raw, ite_eq_right h₁, ite_eq_right h₂, min_eq_left (show k ≤ n - k by omega),
          min_eq_right (show n - (k + 1) ≤ k + 1 by omega), add_zero]
        congr 1
        omega

theorem sum_w (n : ℕ) : ∑ i : Fin n, w n i = 0 := by
  change ∑ i : Fin n, raw n i.val = 0
  rw [Fin.sum_univ_eq_sum_range, prefix_range n n le_rfl]
  simp

theorem prefix_w (n k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then w n i else 0) = (min k (n - k) : ℕ) := by
  change (∑ i : Fin n, (fun j : ℕ => if j < k then raw n j else 0) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < k then raw n j else 0)]
  nth_rw 1 [← Nat.add_sub_of_le hk]
  rw [Finset.sum_range_add]
  rw [show (∑ i ∈ Finset.range (n - k), if k + i < k then raw n (k + i) else 0) = 0 by
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (by omega)]
  rw [add_zero]
  have he : (∑ i ∈ Finset.range k, if i < k then raw n i else 0) =
      ∑ i ∈ Finset.range k, raw n i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_left (Finset.mem_range.mp hi)
  rw [he, prefix_range n k hk]

private theorem squares (m : ℕ) : (∑ k ∈ Finset.range m, (k : ℚ)^2) =
    (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem shifted_squares (m : ℕ) :
    (∑ k ∈ Finset.range m, ((k : ℚ) + 1)^2) =
      ((m : ℚ) + 1) * (m : ℚ) * (2 * (m : ℚ) + 1) / 6 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem split_squares (m q : ℕ) (h₁ : m ≤ q) (h₂ : q ≤ m + 1) :
    (∑ k ∈ Finset.range (q + m), ((min k (q + m - k) : ℕ) : ℚ)^2) =
      (∑ k ∈ Finset.range q, (k : ℚ)^2) + ∑ k ∈ Finset.range m, ((k : ℚ) + 1)^2 := by
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [min_eq_left (show k ≤ q + m - k by omega)]
  · rw [← Finset.sum_range_reflect (fun k => ((min (q + k) (q + m - (q + k)) : ℕ) : ℚ)^2)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [min_eq_right (show q + m - (q + (m - 1 - k)) ≤ q + (m - 1 - k) by omega),
      show q + m - (q + (m - 1 - k)) = k + 1 by omega, Nat.cast_add, Nat.cast_one]

def cutEnergy (n : ℕ) : ℚ :=
  2 * ∑ k ∈ Finset.range n, (∑ i : Fin n, if i.val < k then w n i else 0)^2

private theorem cutEnergy_eq (n : ℕ) : cutEnergy n =
    2 * ∑ k ∈ Finset.range n, ((min k (n - k) : ℕ) : ℚ)^2 := by
  unfold cutEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [prefix_w n k (Nat.le_of_lt (Finset.mem_range.mp hk))]

theorem cutEnergy_even (m : ℕ) : cutEnergy (2*m) =
    ((2*m : ℕ) : ℚ) * (((2*m : ℕ) : ℚ)^2 + 2) / 6 := by
  rw [show 2*m = m + m by omega, cutEnergy_eq, split_squares m m (by omega) (by omega),
    squares, shifted_squares, Nat.cast_add]
  ring

theorem cutEnergy_odd (m : ℕ) : cutEnergy (2*m+1) =
    ((2*m+1 : ℕ) : ℚ) * (((2*m+1 : ℕ) : ℚ)^2 - 1) / 6 := by
  rw [show 2*m+1 = (m+1) + m by omega, cutEnergy_eq,
    split_squares m (m+1) (by omega) (by omega), squares, shifted_squares]
  push_cast
  ring

theorem cutEnergy_lower (n : ℕ) :
    (n : ℚ) * ((n : ℚ)^2 - 1) / 6 ≤ cutEnergy n := by
  obtain ⟨m, hm | hm⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2, by omega⟩
  · rw [hm, cutEnergy_even]
    have hn : 0 ≤ ((2*m : ℕ) : ℚ) := by positivity
    nlinarith
  · rw [hm, cutEnergy_odd]

end LatinMedian
