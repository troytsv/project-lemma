module

public import Lemma039.SelectionSpec
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace LatinSelect

variable {B R C : ℕ} {α : ℝ}

/-- Both roundings use the same closed unit interval. The duplication
    cost counts the natural number of extra classes, including both
    exceptional contributions in (14). -/
theorem rounded_bounds (hR : 0 < R) (hα : 1 / 2 ≤ α)
    (hB : α * R < B) (hBR : B < R)
    (hlo : (B : ℝ) / α ≤ C) (hhi : (C : ℝ) ≤ B / α + 1) :
    R < C ∧ C ≤ 2 * R ∧ (B : ℝ) / C ≤ α ∧ α - B / (C : ℝ) ≤ 1 / (R : ℝ) ∧
    5 * (B : ℝ) * ((C - R : ℕ) : ℝ) / (3 * (C : ℝ)^2) ≤
      5 / 3 * ((B : ℝ) / R / α - 1 + 1 / (R : ℝ)) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have ha : 0 < α := by linarith only [hα]
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hbr : (B : ℝ) < R := by exact_mod_cast hBR
  have ha1 : α < 1 := lt_of_mul_lt_mul_right
    (show α * R < 1 * (R : ℝ) by rw [one_mul]; exact hB.trans hbr) hr.le
  have hrc : (R : ℝ) < C := lt_of_lt_of_le
    ((lt_div_iff₀ ha).mpr (by rw [mul_comm]; exact hB)) hlo
  have hRC : R < C := by exact_mod_cast hrc
  have hc := hr.trans hrc
  have hratio : (B : ℝ) / C ≤ α := by
    rw [div_le_iff₀ hc, mul_comm]
    exact (div_le_iff₀ ha).mp hlo
  refine ⟨hRC, ?_, hratio, ?_, ?_⟩
  · have hb1 : (B : ℝ) + 1 ≤ R := by exact_mod_cast (show B + 1 ≤ R from hBR)
    have htwice : (B : ℝ) / α ≤ 2 * (B : ℝ) := by
      rw [div_le_iff₀ ha]
      linarith only [mul_le_mul_of_nonneg_left hα hb]
    have h : (C : ℝ) ≤ 2 * (R : ℝ) := by linarith only [hhi, htwice, hb1]
    exact_mod_cast h
  · have ht : ((C : ℝ) - 1) * α ≤ B := (le_div_iff₀ ha).mp (by linarith only [hhi])
    refine le_trans ?_ (div_le_div_of_nonneg_left zero_le_one hr hrc.le)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hc]
    linarith only [ht, ha1]
  · rw [Nat.cast_sub hRC.le]
    have hd := sub_nonneg.mpr hrc.le
    calc
      5 * (B : ℝ) * (C - (R : ℝ)) / (3 * (C : ℝ)^2) =
          5 / 3 * ((B : ℝ) / C * ((C - (R : ℝ)) / C)) := by
            rw [div_mul_div_comm (B : ℝ) (C : ℝ), div_mul_div_comm, sq, mul_assoc]
      _ ≤ 5 / 3 * ((C - (R : ℝ)) / R) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (mul_le_of_le_one_left (div_nonneg hd hc.le) (hratio.trans ha1.le)).trans
          (div_le_div_of_nonneg_left hd hr hrc.le)
      _ ≤ 5 / 3 * (((B : ℝ) / α + 1 - R) / R) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith only [hhi]) hr.le) (by norm_num)
      _ = _ := by
        rw [sub_div, add_div, div_self hr.ne', div_right_comm]
        ring

/-- Ceiling suffices for the closed range. -/
theorem ceil_bounds (hR : 0 < R) (hα : 1 / 2 ≤ α) (hB : α * R < B) (hBR : B < R) :
    let C := ⌈(B : ℝ) / α⌉₊
    R < C ∧ C ≤ 2 * R ∧ (B : ℝ) / C ≤ α ∧ α - B / (C : ℝ) ≤ 1 / (R : ℝ) ∧
    5 * (B : ℝ) * ((C - R : ℕ) : ℝ) / (3 * (C : ℝ)^2) ≤
      5 / 3 * ((B : ℝ) / R / α - 1 + 1 / (R : ℝ)) := by
  have ha : 0 < α := by linarith only [hα]
  exact rounded_bounds hR hα hB hBR (Nat.le_ceil _)
    (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg B) ha.le)).le

/-- A strict endpoint approach needs no irrationality argument. At an
    integral quotient this deliberately takes one more class than ceiling. -/
theorem floor_succ_bounds (hR : 0 < R) (hα : 1 / 2 ≤ α) (hB : α * R < B) (hBR : B < R) :
    let C := ⌊(B : ℝ) / α⌋₊ + 1
    R < C ∧ C ≤ 2 * R ∧ (B : ℝ) / C < α ∧ α - B / (C : ℝ) ≤ 1 / (R : ℝ) ∧
    5 * (B : ℝ) * ((C - R : ℕ) : ℝ) / (3 * (C : ℝ)^2) ≤
      5 / 3 * ((B : ℝ) / R / α - 1 + 1 / (R : ℝ)) := by
  let C := ⌊(B : ℝ) / α⌋₊ + 1
  have ha : 0 < α := by linarith only [hα]
  have hlo : (B : ℝ) / α < C := by
    simp only [C, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hhi : (C : ℝ) ≤ B / α + 1 := by
    simp only [C, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (div_nonneg (Nat.cast_nonneg B) ha.le)]
  obtain ⟨hrc, hcr, _, hgap, hprice⟩ := rounded_bounds hR hα hB hBR hlo.le hhi
  have hc : (0 : ℝ) < C := by exact_mod_cast hR.trans hrc
  have hstrict : (B : ℝ) / C < α := by
    rw [div_lt_iff₀ hc, mul_comm]
    exact (div_lt_iff₀ ha).mp hlo
  exact ⟨hrc, hcr, hstrict, hgap, hprice⟩

end LatinSelect
