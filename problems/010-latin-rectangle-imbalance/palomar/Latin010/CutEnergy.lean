module

public import Latin010.Median

@[expose] public section

open Finset
open scoped BigOperators

namespace LatinMedian

variable {n : ℕ}

def energy (x : Fin n → ℚ) (p : Fin n ≃ Fin n) : ℚ :=
  -∑ i, ∑ j, x i * x j * |((p i).val : ℚ) - (p j).val|

def below (i : Fin n) (k : ℕ) : ℚ := if i.val < k then 1 else 0

private theorem sum_below (i : Fin n) :
    (∑ k ∈ range n, below i k) = (n : ℚ) - (i.val + 1 : ℕ) := by
  have hi : i.val + 1 ≤ n := i.isLt
  nth_rw 1 [← Nat.add_sub_of_le hi]
  rw [Finset.sum_range_add]
  rw [show (∑ k ∈ range (i.val+1), below i k) = 0 by
    apply Finset.sum_eq_zero
    intro k hk
    exact ite_eq_right (by have := mem_range.mp hk; omega)]
  rw [show (∑ k ∈ range (n - (i.val+1)), below i (i.val+1+k)) = (n - (i.val+1) : ℕ) by
    have he : (∑ k ∈ range (n - (i.val+1)), below i (i.val+1+k)) =
        ∑ _ ∈ range (n - (i.val+1)), (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro k _
      exact ite_eq_left (by omega)
    rw [he]; simp]
  rw [zero_add, Nat.cast_sub hi]

private theorem dist_eq_sum (a b : Fin n) :
    |(a.val : ℚ) - (b.val : ℚ)| =
      ∑ k ∈ range n, (below a k - below b k)^2 := by
  suffices h : ∀ (i j : Fin n), i.val ≤ j.val →
      |(i.val : ℚ) - (j.val : ℚ)| = ∑ k ∈ range n, (below i k - below j k)^2 by
    rcases le_total a.val b.val with hab | hba
    · exact h a b hab
    · rw [abs_sub_comm, h b a hba]
      apply Finset.sum_congr rfl
      intro k _
      ring
  intro i j hij
  have ht : (∑ k ∈ range n, (below i k - below j k)^2) =
      ∑ k ∈ range n, (below i k - below j k) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hj : j.val < k
    · simp [below, hj, lt_of_le_of_lt hij hj]
    · by_cases hi : i.val < k <;> norm_num [below, hi, hj]
  have hij' : (i.val : ℚ) ≤ j.val := by exact_mod_cast hij
  rw [ht, Finset.sum_sub_distrib, sum_below, sum_below, abs_of_nonpos (sub_nonpos.mpr hij')]
  push_cast
  ring

private theorem square_cut_sum (x : Fin n → ℚ) (p : Fin n ≃ Fin n)
    (hzero : ∑ i, x i = 0) (k : ℕ) :
    (∑ i, ∑ j, x i * x j * (below (p i) k - below (p j) k)^2) =
      -2 * (∑ i, if (p i).val < k then x i else 0)^2 := by
  let u := fun i => if (p i).val < k then x i else 0
  have h (i j : Fin n) : x i * x j * (below (p i) k - below (p j) k)^2 =
      u i * x j + x i * u j - (2 * u i) * u j := by
    by_cases hi : (p i).val < k <;> by_cases hj : (p j).val < k <;>
      simp [below, u, hi, hj]
    ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [← Finset.sum_mul, hzero]
  simp only [mul_zero, zero_mul, zero_add, zero_sub, ← Finset.mul_sum]
  change -(2 * (∑ i, u i) * ∑ j, u j) = -2 * (∑ i, u i)^2
  ring

/-- Signed line-metric cut identity. TrureTuring's `PerfectBalanceDimension`
uses this identity for perfect balance. Here we prove it by squared differences
of threshold indicators. -/
theorem energy_eq_cut_sum (x : Fin n → ℚ) (p : Fin n ≃ Fin n)
    (hzero : ∑ i, x i = 0) : energy x p =
      2 * ∑ k ∈ range n, (∑ i, if (p i).val < k then x i else 0)^2 := by
  unfold energy
  simp_rw [dist_eq_sum, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := range n)]
  simp_rw [square_cut_sum x p hzero]
  rw [← Finset.mul_sum, neg_mul]
  norm_num [Finset.mul_sum]

theorem energy_nonneg (x : Fin n → ℚ) (p : Fin n ≃ Fin n)
    (hzero : ∑ i, x i = 0) : 0 ≤ energy x p := by
  rw [energy_eq_cut_sum x p hzero]
  positivity

theorem energy_median (n : ℕ) : energy (w n) (Equiv.refl (Fin n)) = cutEnergy n :=
  energy_eq_cut_sum _ _ (sum_w n)

theorem energy_pullback (p : Fin n ≃ Fin n) : energy (fun i => w n (p i)) p = cutEnergy n := by
  rw [← energy_median]
  unfold energy
  congr 1
  let f (a b : Fin n) : ℚ := w n a * w n b * |(a.val : ℚ) - b.val|
  change (∑ i, ∑ j, f (p i) (p j)) = ∑ i, ∑ j, f i j
  calc
    _ = ∑ i, ∑ j, f (p i) j := Finset.sum_congr rfl (fun i _ => Equiv.sum_comp p (f (p i)))
    _ = _ := Equiv.sum_comp p (fun i => ∑ j, f i j)

end LatinMedian
