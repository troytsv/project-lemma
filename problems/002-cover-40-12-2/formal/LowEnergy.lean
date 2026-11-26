import HighClasses

/-! Exact low and mixed energies in the twenty-low type quotient. -/
namespace CoverForty.Incidence
open Finset
noncomputable section

def lowCost (B : Blocks) (T : Finset Block) : ℕ := ∑ y ∈ low B, rowExcess T (row B y)
def mixedCost (B : Blocks) : ℕ := ∑ T ∈ highTypes B, copies B T * lowCost B T

theorem low_mixed_budget {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) :
    (∑ x ∈ low B, ∑ y ∈ (low B).erase x, excess B x y) + mixedCost B = 100 := by
  have each (x : Point) (hx : x ∈ low B) :
      (∑ y ∈ (low B).erase x, excess B x y) +
        (∑ T ∈ highTypes B, copies B T * rowExcess T (row B x)) = 5 := by
    have b := class_budget full cov n x
    have r := (mem_filter.mp hx).2
    have card : (row B x).card = 4 := r
    have diag : excess B x x = 3 := by simp [excess,hits,card]
    rw [← sum_erase_add (low B) _ hx,diag] at b
    simp only [rowExcess,inter_comm (row B x)] at b ⊢
    omega
  have sums := sum_congr rfl each
  rw [sum_add_distrib,sum_comm (s := low B) (t := highTypes B)] at sums
  simp only [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,n] at sums
  exact sums

/-- A low-low excess of zero, one, two or three has square e²=e+bonus. -/
theorem projected_low_energy {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) (a : ℝ) :
    (∑ x ∈ low B, ∑ y ∈ low B, ((hits B x y : ℝ) - (1+a))^2) =
      20*(3-a)^2 + 380*a^2 + (1-2*a)*(100-(mixedCost B : ℝ)) + totalBonus B := by
  have rk (x : Point) (hx : x ∈ low B) := (mem_filter.mp hx).2
  have each (x : Point) (hx : x ∈ low B) (y : Point) :
      ((hits B x y : ℝ) - (1+a))^2 =
        a^2 + (1-2*a)*excess B x y + bonus B x y := by
    have pos := positive_hits cov x y
    have lim : hits B x y ≤ 4 := (card_le_card inter_subset_left).trans_eq (rk x hx)
    have eq : excess B x y + 1 = hits B x y := Nat.sub_add_cancel pos
    have b : excess B x y ≤ 3 := by omega
    rw [← eq]
    interval_cases h : excess B x y <;> norm_num [bonus,h] <;> ring
  have per (x : Point) (hx : x ∈ low B) :
      (∑ y ∈ low B, ((hits B x y : ℝ)-(1+a))^2) =
      (3-a)^2 + 19*a^2 + (1-2*a)*(∑ y ∈ (low B).erase x, (excess B x y : ℝ)) +
        ∑ y ∈ (low B).erase x, (bonus B x y : ℝ) := by
    have s : ((low B).erase x).card = 19 := by rw [card_erase_of_mem hx,n]
    rw [← sum_erase_add (low B) _ hx,sum_congr rfl (fun y _ => each x hx y)]
    have diag : hits B x x = 4 := by simpa [hits,rank] using rk x hx
    rw [diag]
    simp only [sum_add_distrib,← mul_sum,sum_const,s,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [sum_congr rfl per]
  simp only [sum_add_distrib,← mul_sum,sum_const,n,nsmul_eq_mul,Nat.cast_ofNat]
  have budget := low_mixed_budget full cov n
  have br : (∑ x ∈ low B, ∑ y ∈ (low B).erase x, (excess B x y : ℝ)) =
      100 - mixedCost B := by exact_mod_cast (show
        (∑ x ∈ low B, ∑ y ∈ (low B).erase x, excess B x y : ℤ) = 100 - (mixedCost B : ℤ) by
          exact sub_eq_of_eq_add (by exact_mod_cast budget.symm) |>.symm)
  rw [br]
  unfold totalBonus
  push_cast
  ring

theorem projected_cross_energy {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (n : (low B).card = 20) {T : Finset Block}
    (ht : T ∈ highTypes B) (b : ℝ) :
    (∑ x ∈ low B, ((rowExcess T (row B x) : ℝ) - b)^2) ≤
      20*b^2 + ((if copies B T = 1 then 3 else if copies B T = 2 then 2 else 1)-2*b) *
        lowCost B T := by
  let m := copies B T
  let c : ℕ := if m = 1 then 3 else if m = 2 then 2 else 1
  have mult := class_bounds cap cov ht
  have each (x : Point) (hx : x ∈ low B) : ((rowExcess T (row B x) : ℝ)-b)^2 ≤
      b^2 + ((c : ℝ)-2*b)*rowExcess T (row B x) := by
    have cost := mixed_class_cost cap cov hx T
    have rank4 := (mem_filter.mp hx).2
    have bound : (T ∩ row B x).card ≤ 4 := (card_le_card inter_subset_right).trans_eq rank4
    have flip : rowExcess (row B x) T = rowExcess T (row B x) := by simp [rowExcess,inter_comm]
    rw [flip] at cost
    have e3 : rowExcess T (row B x) ≤ 3 := by unfold rowExcess; omega
    have emax : rowExcess T (row B x) ≤ c := by
      dsimp [c,m]
      by_cases one : copies B T = 1
      · simpa [one] using e3
      by_cases two : copies B T = 2
      · norm_num [two]
        rw [two] at cost
        omega
      · simp only [one,two,ite_false]
        have atLeast : 3 ≤ copies B T := by omega
        have le := Nat.mul_le_mul_right (rowExcess T (row B x)) atLeast
        omega
    have er : (rowExcess T (row B x) : ℝ) ≤ c := by exact_mod_cast emax
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ rowExcess T (row B x) by positivity) (sub_nonneg.mpr er)]
  have h := sum_le_sum each
  simp only [sum_add_distrib,sum_const,n,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum] at h
  simpa [lowCost,c,m] using h

#print axioms projected_low_energy
#print axioms projected_cross_energy
end
end CoverForty.Incidence
