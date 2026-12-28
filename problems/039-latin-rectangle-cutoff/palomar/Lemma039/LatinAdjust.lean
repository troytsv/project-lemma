module

public import Lemma039.LatinProfile

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {E : Type*} [Fintype E] [DecidableEq E] {τ : E → E}
  {m p : ℕ} [Fact p.Prime] {N : ℝ}

/-- Exact first-order effect, tested before any empirical rounding takes place. -/
theorem profile_moment (p : ℕ) (f : Signal τ) (N : ℝ) (i : E × Bool) (a : E)
    {S : Finset ℝ} (q : Rule S) (inc : f.knots ∪ controlCuts ⊆ S) :
    q.val (fun t => (1-2*t)*(profile p f N i a t - t)) = probe τ N i a / width p := by
  have e : (fun t => (1-2*t)*(profile p f N i a t - t)) =
      fun t => eps p * ((1-2*t)*f.G a t) +
        (probe τ N i a/width p)*((1-2*t)*control t) := by
    funext t
    unfold profile
    ring
  rw [e,q.add,q.mul,q.mul,f.first q (Subset.trans subset_union_left inc),
    control_moment q (Subset.trans subset_union_right inc),mul_zero,mul_one,zero_add]

variable [Nonempty E]

theorem empirical_shift (p : ℕ) [Fact p.Prime] (f : Signal τ) (N : ℝ) (i : E × Bool)
    (h : Balanced (profile p f N i) (choice p f N i)) (z : E → H m) (b : H m) (a : E) :
    |width p * cost p z (choice p f N i) b a - probe τ N i a| ≤ 14 := by
  let g := choice p f N i
  obtain ⟨S,q,hc,h0,ha⟩ := exists_rule_for (f.knots ∪ controlCuts) p z g b
  have hdiff :
      |cost p z g b a - probe τ N i a / width p| ≤ 14 / width p := by
    rw [← first_cost q h0 z g b a (ha a), ← profile_moment p f N i a q hc, ← q.sub]
    apply q.norm
    intro t lo hi
    rw [← mul_sub,dev,sub_sub_sub_cancel_right,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith only [hi],by linarith only [lo]⟩)).trans (cdf_close p h z b a t lo.le hi.le)
  have d := wide p
  have scaled := mul_le_mul_of_nonneg_left hdiff d.le
  rw [← mul_div_assoc (width p) 14, mul_div_cancel_left₀ _ d.ne'] at scaled
  change |width p * cost p z g b a - probe τ N i a| ≤ _
  rw [← mul_div_cancel₀ (probe τ N i a) d.ne', ← mul_sub,
    abs_mul, abs_of_pos d]
  exact scaled

theorem err_shift [NeZero m] (p : ℕ) [Fact p.Prime] (f : Signal τ) (N : ℝ) (i : E × Bool)
    (h : Balanced (profile p f N i) (choice p f N i)) (z : E → H m) (a : E) :
    |width p * err p z (choice p f N i) a - probe τ N i a| ≤ 14 := by
  have H := rowMean_abs (m := m) fun b _ => empirical_shift p f N i h z b a
  rw [rowMean_sub,rowMean_mul,rowMean_const] at H
  exact H

theorem actual_law [NeZero m] (ht : Function.Involutive τ) (f : Signal τ) (n : 0 < N)
    (large : (Fintype.card E:ℝ)*14 ≤ N) (hp : eps p * scale f.K N ≤ 1/2)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) :
    ∃ μ : Law (E × Bool), (Fraction N → ExactWeights μ) ∧ ∀ a,
      |∑ i, μ.w i * err p z (choice p f N i) a| ≤ 1/(3 * width p^2) :=
  calibrate p ht n large z _ _ (balance ht f n.le hp) (choice_sym p ht f N z neg)
    (fun i a => err_shift p f N i (balance ht f n.le hp i) z a)

end LatinCalibration
end
