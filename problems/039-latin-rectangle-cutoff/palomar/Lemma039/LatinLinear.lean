module

public import Lemma039.LatinRank

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {I : Type*} [Fintype I]

theorem law_const (μ : Law I) (a : ℝ) : ∑ i, μ.w i * a = a := by
  rw [← sum_mul, μ.sum_one, one_mul]

theorem law_abs (μ : Law I) (f : I → ℝ) {A : ℝ} (h : ∀ i, |f i| ≤ A) :
    |∑ i, μ.w i * f i| ≤ A := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (law_const μ A).le
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (μ.nonneg i)]
  exact mul_le_mul_of_nonneg_left (h i) (μ.nonneg i)

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
  {m p : ℕ} [NeZero m] [Fact p.Prime] {τ : E → E} {z : E → H m}

theorem width_fraction (p : ℕ) : Fraction (width p) := (Fraction.nat p).sub Fraction.one

omit [Nonempty E] [DecidableEq E] [NeZero m] in
theorem mid_fraction (z : E → H m) (g : E → ℝ → ℝ) (b : H m) (a : E) (s : ZMod p) :
    Fraction (mid z g b a s) := by
  apply Fraction.div _ ((Fraction.nat _).mul (width_fraction p))
  refine Fraction.sum _ (fun _ => Fraction.sum _ (fun _ => ?_))
  unfold credit
  split
  · exact Fraction.one
  · split
    · exact Fraction.one.div Fraction.two
    · exact Fraction.zero

omit [Nonempty E] [DecidableEq E] in
theorem err_fraction (p : ℕ) [Fact p.Prime] (z : E → H m) (g : E → ℝ → ℝ) (a : E) :
    Fraction (err p z g a) := by
  unfold err rowMean cost sMean
  apply Fraction.div _ (Fraction.nat _)
  refine Fraction.sum _ fun b => Fraction.div (Fraction.sum _ fun s => ?_) (width_fraction p)
  have e := mid_fraction z g b a s
  unfold ell
  rw [sq]
  exact (((e.mul e).sub e).add (Fraction.one.div Fraction.two)).sub (Fraction.one.div Fraction.three)

/-- For actual midranks, the equality of the calibrated means leaves only
    the pooled cubic tie correction. -/
theorem calibrate (p : ℕ) [Fact p.Prime] {N C : ℝ} (ht : Function.Involutive τ)
    (np : 0 < N) (large : (Fintype.card E : ℝ)*C ≤ N)
    (z : E → H m) (F g : E × Bool → E → ℝ → ℝ)
    (pairs : ∀ i, Balanced (F i) (g i)) (sym : ∀ i, Compatible τ z (g i))
    (close : ∀ i a, |width p * err p z (g i) a - probe τ N i a| ≤ C) :
    ∃ μ : Law (E × Bool), (Fraction N → ExactWeights μ) ∧ ∀ a, |∑ i, μ.w i * err p z (g i) a| ≤ 1 / (3 * width p^2) := by
  obtain ⟨μ, rat, h⟩ := common_law ht np large (fun i a => width p * err p z (g i) a)
    close (by intro i a; rw [err_even p (sym i)])
  refine ⟨μ, fun q => rat q (fun i a => (width_fraction p).mul (err_fraction p z (g i) a)), ?_⟩
  intro a
  have e : ∑ i, μ.w i * err p z (g i) a =
      ∑ i, μ.w i * ((∑ c, err p z (g i) c) / (Fintype.card E : ℝ)) := by
    apply mul_left_cancel₀ (wide p).ne'
    have h' := h a
    simp only [← mul_sum, mul_div_assoc] at h'
    simp only [mul_sum, mul_left_comm (width p)]
    simpa only [mul_sum, mul_left_comm (width p)] using h'
  rw [e]
  apply law_abs
  intro i
  exact pooled z _ (fun b _ j _ => tie_cap (pairs i) z b j)

end LatinCalibration
end
