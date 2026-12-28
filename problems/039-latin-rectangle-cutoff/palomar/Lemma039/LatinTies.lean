module

public import Mathlib.Algebra.BigOperators.Field
public import Lemma039.Credit

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {U : Type*}

def midpoint (A : Finset U) (f : U → ℝ) (i : U) :=
  (∑ j ∈ A, credit (f j) (f i)) / (A.card : ℝ)

private theorem credit_up {x y : ℝ} (h : x < y) : credit x y = 1 := by
  simp [credit, h]

private theorem credit_down {x y : ℝ} (h : x < y) : credit y x = 0 := by
  simp [credit, not_lt.mpr h.le, h.ne']

private theorem credit_self (x : ℝ) : credit x x = 1/2 := by
  simp [credit]

private theorem credit_flip (x y : ℝ) : credit x y + credit y x = 1 := by
  rcases lt_trichotomy x y with h | h | h
  · simp [credit_up h, credit_down h]
  · subst y
    norm_num [credit_self]
  · simp [credit_up h, credit_down h]

/-- The three choices of the largest score receive total weight one unless
    all three scores coincide, in which case each receives one quarter. -/
private theorem credit_triple (x y z : ℝ) :
    credit y x * credit z x + credit x y * credit z y + credit x z * credit y z =
      1 - (if y = x then (1 : ℝ) else 0) * (if z = x then (1 : ℝ) else 0) / 4 := by
  rcases lt_trichotomy x y with h | h | h
  · simp only [credit_up h, credit_down h, ite_eq_right h.ne', zero_mul, zero_add,
      one_mul, zero_div, sub_zero]
    rcases lt_or_ge z y with hz | hz
    · simp [credit_up hz, credit_down hz]
    · rw [credit_up (lt_of_lt_of_le h hz), one_mul]
      exact credit_flip z y
  · subst y
    rcases lt_trichotomy z x with hz | hz | hz
    · norm_num [credit_self, credit_up hz, credit_down hz, hz.ne]
    · subst z
      norm_num [credit_self]
    · norm_num [credit_self, credit_up hz, credit_down hz, hz.ne']
  · simp only [credit_up h, credit_down h, ite_eq_right h.ne, zero_mul, add_zero,
      one_mul, zero_div, sub_zero]
    rcases lt_or_ge z x with hz | hz
    · simp [credit_up hz, credit_down hz]
    · rw [credit_up (lt_of_lt_of_le h hz), mul_one]
      exact credit_flip z x

private theorem triple_sum (A : Finset U) (q : U → U → U → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ A, (q i j k + q j i k + q k i j)) =
      3 * (∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ A, q i j k) := by
  have hswap : (∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ A, q j i k) =
      ∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ A, q i j k := sum_comm
  have hcycle : (∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ A, q k i j) =
      ∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ A, q i j k := by
    calc
      _ = ∑ i ∈ A, ∑ k ∈ A, ∑ j ∈ A, q k i j :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  simp only [sum_add_distrib, hswap, hcycle]
  ring

private theorem credit_mass (A : Finset U) (f : U → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A, credit (f j) (f i)) = (A.card : ℝ)^2 / 2 := by
  have hswap : (∑ i ∈ A, ∑ j ∈ A, credit (f i) (f j)) =
      ∑ i ∈ A, ∑ j ∈ A, credit (f j) (f i) := sum_comm
  have e : (∑ i ∈ A, ∑ j ∈ A, credit (f j) (f i)) +
      (∑ i ∈ A, ∑ j ∈ A, credit (f i) (f j)) = (A.card : ℝ)^2 := by
    simp only [← sum_add_distrib, credit_flip, sum_const, nsmul_eq_mul]
    ring
  rw [hswap] at e
  linarith only [e]

private theorem credit_square (A : Finset U) (f : U → ℝ) :
    (∑ i ∈ A, (∑ j ∈ A, credit (f j) (f i))^2) =
      (A.card : ℝ)^3 / 3 - (∑ i ∈ A, (tieCount A f i : ℝ)^2) / 12 := by
  have ht (i : U) : (∑ j ∈ A, if f j = f i then (1 : ℝ) else 0) =
      (tieCount A f i : ℝ) := by
    rw [tieCount, natCast_card_filter]
  have e := triple_sum A (fun i j k => credit (f j) (f i) * credit (f k) (f i))
  simp only [credit_triple, sum_sub_distrib, ← sum_div, ← mul_sum, ← sum_mul,
    ht, sum_const, nsmul_eq_mul, ← sq] at e
  linarith only [e]

/-- A tie of size t counts t times in this sum, contributing a cubic correction. -/
theorem tie_exact (A : Finset U) (h : A.Nonempty) (f : U → ℝ) :
    ∑ i ∈ A, (midpoint A f i ^ 2 - midpoint A f i + 1/2 - 1/3) =
      -(∑ i ∈ A, (tieCount A f i : ℝ)^2) / (12 * (A.card : ℝ)^2) := by
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr h
  simp only [midpoint, div_pow, sum_sub_distrib, sum_add_distrib, ← sum_div,
    sum_const, nsmul_eq_mul, credit_square, credit_mass]
  field_simp
  ring

end LatinCalibration
end
