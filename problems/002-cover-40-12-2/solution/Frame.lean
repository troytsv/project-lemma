import Mathlib.Tactic

/-! A weighted frame bound on fifteen coordinates and the final arithmetic
for C(40,12,2). The finite structural reduction is checked separately. -/
namespace CoverForty
open Finset

abbrev Coord := Fin 15

theorem centered_trace (A : Coord → Coord → ℝ) (zero : ∀ i, ∑ j, A i j = 0) :
    (∑ i, A i i)^2 ≤ 14 * ∑ i, ∑ j, (A i j)^2 := by
  classical
  let p (i j : Coord) : ℝ := (if i = j then 1 else 0) - 1/15
  have inner (i : Coord) : ∑ j, p i j * A i j = A i i := by
    simp only [p, sub_mul, sum_sub_distrib, ← mul_sum, zero, mul_zero, sub_zero]
    simp [ite_mul]
  have sq (i : Coord) : ∑ j, (p i j)^2 = 14/15 := by
    have expand (j : Coord) : (p i j)^2 =
        (if i = j then (13:ℝ)/15 else 0) + 1/225 := by
      by_cases h : i = j <;> norm_num [p,h]
    simp_rw [expand]
    rw [sum_add_distrib]
    simp
    norm_num
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Coord × Coord))
    (fun ij => p ij.1 ij.2) (fun ij => A ij.1 ij.2)
  simpa only [Fintype.sum_prod_type, inner, sq, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using (show
    (∑ z : Coord × Coord, p z.1 z.2 * A z.1 z.2)^2 ≤
    14 * ∑ z : Coord × Coord, (A z.1 z.2)^2 from by
      convert cs using 1
      have hn : (∑ z : Coord × Coord, (p z.1 z.2)^2) = 14 := by
        rw [Fintype.sum_prod_type]; simp_rw [sq]; norm_num
      rw [hn])

/-- Weighted frame potential for any finite list of centered vectors. -/
theorem weighted_frame {X : Type*} [Fintype X] (w : X → ℝ) (u : X → Coord → ℝ)
    (center : ∀ x, ∑ i, u x i = 0) :
    (∑ x, w x * ∑ i, (u x i)^2)^2 ≤
      14 * ∑ x, ∑ y, w x * w y * (∑ i, u x i * u y i)^2 := by
  classical
  let A (i j : Coord) := ∑ x, w x * u x i * u x j
  have rows (i : Coord) : ∑ j, A i j = 0 := by
    simp only [A]; rw [sum_comm]; simp only [← mul_sum, center, mul_zero, sum_const_zero]
  have tr : ∑ i, A i i = ∑ x, w x * ∑ i, (u x i)^2 := by
    simp only [A]; rw [sum_comm]; simp only [mul_sum, pow_two, mul_assoc]
  have entries (i j : Coord) : (A i j)^2 =
      ∑ x, ∑ y, (w x * w y) * ((u x i*u y i)*(u x j*u y j)) := by
    simp only [A, pow_two, sum_mul, mul_sum]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _; ring
  have energy : ∑ i, ∑ j, (A i j)^2 =
      ∑ x, ∑ y, w x*w y * (∑ i, u x i * u y i)^2 := by
    simp_rw [entries]
    rw [sum_comm (s := (univ : Finset Coord)) (t := (univ : Finset Coord))]
    simp_rw [sum_comm (s := (univ : Finset Coord)) (t := (univ : Finset X))]
    simp only [pow_two, sum_mul, mul_sum, mul_assoc]
  simpa only [tr,energy] using centered_trace A rows

/-- Certificates for off-diagonal low--low, low--five, and five--five pairs.
Each input e is the actual size of the intersection minus one. -/
theorem low_pair (e : ℕ) (he : e ≤ 3) :
    ((e:ℝ)-1/15)^2 = 1/225 + 13/15*e +
        (if e=2 then 2 else 0) + (if e=3 then 6 else 0) := by
  interval_cases e <;> norm_num
theorem cross_pair (e : ℕ) (he : e ≤ 3) :
    ((e:ℝ)-1/3)^2 ≤ 1/9 + 7/3*e := by interval_cases e <;> norm_num
theorem high_pair (e : ℕ) (he : e ≤ 4) :
    ((e:ℝ)-2/3)^2 ≤ 4/9 + 8/3*e := by interval_cases e <;> norm_num

/-- The quantities LL,LH,HH are the sums of squared centered inner
products for ordered low/low, one orientation low/high, and high/high. -/
theorem closing_contradiction (n : ℕ) (lo : 20 ≤ n) (hi : n ≤ 23)
    (C LL LH HH : ℝ)
    (low : LL ≤ 43/5*n + (n:ℝ)^2/225 + 13/15*(5*n-C) + 12 + 4*6)
    (cross : LH ≤ n*(60-2*(n:ℝ))/9 + 7/3*C)
    (high : HH ≤ 4/9*(60-2*(n:ℝ))^2 + 160/3*(60-2*(n:ℝ)))
    (frame : (44/15*n + 13/21*(60-2*(n:ℝ)))^2 ≤
      14*(LL + 2*(13/70)*LH + (13/70)^2*HH)) : False := by
  interval_cases n <;> norm_num at * <;> linarith

#print axioms centered_trace
#print axioms weighted_frame
#print axioms low_pair
#print axioms cross_pair
#print axioms high_pair
#print axioms closing_contradiction
end CoverForty
