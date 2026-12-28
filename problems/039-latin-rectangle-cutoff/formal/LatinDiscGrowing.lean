import LatinDiscScale

open Finset LatinPhase
noncomputable section
namespace LatinDisc

variable {I E : Type*} [Fintype I] [Fintype E] {m p : ℕ} [NeZero m] [Fact p.Prime]

theorem scaled_change {A B : ℝ} (hp : 5 ≤ p) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hs : B ≤ Real.sqrt (width p)) (μ : Law I) (z : E → H m)
    (g : I → E → ℝ → ℝ) (F : E → ℝ → ℝ)
    (hf : ∀ a, Controlled (F a) B) (ha : ∀ a, Amplitude (F a) A)
    (hX : MidApprox p (A*B) z g F) (a c : E) :
    (∑ r ∈ LatinPhase.regular p, |variation (mixture μ z g a c) (z a) (z c) r|) ≤
      (LatinPhase.regular p).card *
      (7000*A^2*B*(levels p)^3/(width p*Real.sqrt (width p))) := by
  let f (b : H m) (r : ZMod p) := shortfall r
    (fun s t => mixture μ z g a c b s t - raw (theta b (z a)) (theta b (z c)) s t)
  apply row_total f
  intro b hb
  apply weighted_total μ (fun i => midDist z (g i) a c b)
    (raw (theta b (z a)) (theta b (z c)))
  intro i
  have he := (epsilon_size hp).1.le
  have h0 := zero_lt_one.trans_le (rate_terms hp).1
  have hx := zero_lt_one.trans_le hA
  have hy := zero_lt_one.trans_le hB
  have hAmp (j : E) : Amplitude (fun u => epsilon p * F j u) (epsilon p * A) := by
    intro u hu hu'
    rw [abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (ha j u hu hu') he
  have h := (separated_bound hp (theta b (z a)) (theta b (z c))
    (controlled_scale (hf a) he) (controlled_scale (hf c) he)
    (hAmp a) (hAmp c) _ _ (show 0 ≤ A*B/width p by positivity)
    (hX i b hb a) (hX i b hb c)).trans (scaled_price hp hA hB hs)
  rw [actualMean, div_le_iff₀ (by exact_mod_cast (show 0 < p-3 by omega))] at h
  rw [LatinPhase.regular_count hp, mul_comm]
  exact h

/-- Growing-modulus version for the original class labels and common law.
    The profile bounds and the approximation of the midpoints remain inputs. -/
theorem changed_growth (hp : 5 ≤ p) {K : ℝ} (hK : 1 ≤ K)
    (hs : K * (m:ℝ)^3 ≤ Real.sqrt (width p))
    (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ) (F : E → ℝ → ℝ)
    (hf : ∀ a, Controlled (F a) (K*(m:ℝ)^3))
    (ha : ∀ a, Amplitude (F a) (K*m))
    (hX : MidApprox p (K^2*(m:ℝ)^4) z g F) (a c : E) :
    (∑ r ∈ LatinPhase.regular p, |variation (mixture μ z g a c) (z a) (z c) r|) ≤
      (LatinPhase.regular p).card *
      (7000*K^3*(m:ℝ)^5*(levels p)^3/(width p*Real.sqrt (width p))) := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  have hA := one_le_mul_of_one_le_of_one_le hK hm
  have hB := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hm : (1:ℝ) ≤ (m:ℝ)^3)
  rw [show K^2*(m:ℝ)^4 = K*m*(K*(m:ℝ)^3) by ring] at hX
  exact (scaled_change hp hA hB hs μ z g F hf ha hX a c).trans_eq (by ring)

end LatinDisc
