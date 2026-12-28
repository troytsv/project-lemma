module

public import Lemma039.LatinRealizeDarts
public import Lemma039.LatinRealizeLaw

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize
variable {I : Type*} [Fintype I] {k n : ℕ}

theorem tie_row {L : ℝ} (hL : 0 ≤ L) (f : Fin n → ℝ) (ht : ∀ x, tieSize f x ≤ L) :
    (∑ e ∈ darts n, |coinGap f e.1 e.2 - midGap f e.1 e.2|) ≤ n * L^2 := by
  rw [darts_sum (fun x y => |coinGap f x y - midGap f x y|)]
  have per (x : Fin n) :
      (∑ y, if x = y then (0:ℝ) else |coinGap f x y-midGap f x y|) ≤ L^2 := by
    calc
      _ ≤ ∑ y, if f y = f x then L else 0 := by
        apply sum_le_sum
        intro y _
        split
        · split <;> simp [hL]
        · exact gap_tax f ht x y
      _ = tieSize f x * L := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        rfl
      _ ≤ L^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (ht x) hL
  exact (sum_le_sum (fun x _ => per x)).trans_eq (by simp)

theorem mix_loss {P : Type*} (μ : Law I) (S : Finset P) (f g : I → P → ℝ)
    {C : ℝ} (h : ∀ i, ∑ u ∈ S, |f i u - g i u| ≤ C) :
    (∑ u ∈ S, |avg μ (fun i => f i u) - avg μ (fun i => g i u)|) ≤ C := by

  calc
    _ ≤ ∑ u ∈ S, ∑ i, μ.w i * |f i u - g i u| := by
      apply sum_le_sum
      intro u _
      rw [avg,avg, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun i _ => ?_))
      rw [← mul_sub,abs_mul,abs_of_nonneg (μ.nonneg i)]
    _ ≤ ∑ i, μ.w i * C := by
      rw [sum_comm]
      refine sum_le_sum (fun i _ => ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h i) (μ.nonneg i)
    _ = C := by rw [← sum_mul,μ.sum_one,one_mul]

theorem tie_law (μ : Law I) (f : I → Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (ht : ∀ i x, tieSize (f i) x ≤ L) :
    (∑ e ∈ darts n, |expected μ f e.1 e.2 - observed μ f e.1 e.2|) ≤ n * L^2 := by
  simp only [coin_mean,observed]
  exact mix_loss μ (darts n) (fun i e => coinGap (f i) e.1 e.2)
    (fun i e => midGap (f i) e.1 e.2) (fun i => tie_row hL (f i) (ht i))

end LatinRealize
