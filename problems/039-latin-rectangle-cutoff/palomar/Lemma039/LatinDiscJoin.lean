module

public import Lemma039.LatinDiscLimit
public import Lemma039.Mixture

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc

variable {I E : Type*} [Fintype I] [Fintype E] {m p : ℕ} [NeZero m] [Fact p.Prime]

def shortfall (r : ZMod p) (D : ZMod p → ZMod p → ℝ) := lineMean r D - squareMean D

theorem weighted_shortfall (μ : Law I) (D : I → ZMod p → ZMod p → ℝ)
    (B₀ : ZMod p → ZMod p → ℝ) (r : ZMod p) :
    shortfall r (fun s t => (∑ i, μ.w i * D i s t) - B₀ s t) =
      ∑ i, μ.w i * shortfall r (fun s t => D i s t - B₀ s t) := by
  have e : (fun s t => (∑ i, μ.w i * D i s t) - B₀ s t) =
      fun s t => ∑ i, μ.w i * (D i s t - B₀ s t) := by
    funext s t
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, μ.sum_one, one_mul]
  rw [e, shortfall, lineMean, squareMean, lineSum, squareSum]
  have hS (s : ZMod p) :
      (∑ t ∈ LatinPhase.star p, ∑ i, μ.w i * (D i s t - B₀ s t)) =
        ∑ i, μ.w i * ∑ t ∈ LatinPhase.star p, (D i s t - B₀ s t) := by
    rw [sum_comm]
    simp only [mul_sum]
  simp_rw [hS]
  rw [sum_comm (s := LatinPhase.star p), sum_comm (s := LatinPhase.star p)]
  simp only [shortfall, lineMean, lineSum, squareMean, squareSum, mul_sub,
    mul_sum, ← mul_div_assoc, sum_sub_distrib, sub_div, ← sum_div]

theorem weighted_total (μ : Law I) (D : I → ZMod p → ZMod p → ℝ)
    (B₀ : ZMod p → ZMod p → ℝ) (R : Finset (ZMod p))
    {V : ℝ} (hD : ∀ i, ∑ r ∈ R, |shortfall r (fun s t => D i s t - B₀ s t)| ≤ V) :
    ∑ r ∈ R, |shortfall r (fun s t => (∑ i, μ.w i * D i s t) - B₀ s t)| ≤ V := by
  simp_rw [weighted_shortfall μ D B₀]
  refine (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ i, μ.w i * V := by
      apply sum_le_sum
      intro i _
      simp only [abs_mul,abs_of_nonneg (μ.nonneg i),← mul_sum]
      exact mul_le_mul_of_nonneg_left (hD i) (μ.nonneg i)
    _ = V := by rw [← sum_mul, μ.sum_one, one_mul]

omit [Fact p.Prime] in
theorem row_total (f : H m → ZMod p → ℝ) (R : Finset (ZMod p))
    {V : ℝ} (h : ∀ b ∈ L m, ∑ r ∈ R, |f b r| ≤ V) :
    (∑ r ∈ R, |rowMean m (fun b => f b r)|) ≤ V := by
  rw [← rowMean_const m V]
  simp only [rowMean, abs_div, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (B m:ℝ)), ← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)).trans
    (sum_comm.trans_le (sum_le_sum h))

def MidApprox (p : ℕ) [Fact p.Prime] (K : ℝ) (z : E → H m) (g : I → E → ℝ → ℝ)
    (F : E → ℝ → ℝ) := ∀ i, ∀ b ∈ L m, ∀ a, ∀ s : ZMod p, s ≠ 0 →
    |mid z (g i) b a s - (score (theta b (z a)) s -
      epsilon p * F a (score (theta b (z a)) s))| ≤ K/width p

theorem changed (hp : 5 ≤ p) {K : ℝ} (hK : 1 ≤ K) (μ : Law I) (z : E → H m)
    (g : I → E → ℝ → ℝ) (F : E → ℝ → ℝ)
    (hf : ∀ a, Controlled (F a) K) (hX : MidApprox p K z g F) (a c : E) :
    (∑ r ∈ LatinPhase.regular p, |variation (mixture μ z g a c) (z a) (z c) r|) ≤
      (LatinPhase.regular p).card * rate p K := by
  let f (b : H m) (r : ZMod p) := shortfall r
    (fun s t => mixture μ z g a c b s t - raw (theta b (z a)) (theta b (z c)) s t)
  apply row_total f
  intro b hb
  apply weighted_total μ (fun i => midDist z (g i) a c b)
    (raw (theta b (z a)) (theta b (z c)))
  intro i
  have h := rank_rate hp hK _ _ (hf a) (hf c) (epsilon_size hp).1.le
    (epsilon_size hp).2 _ _ (hX i b hb a) (hX i b hb c)
  rw [actualMean, div_le_iff₀ (by exact_mod_cast (show 0 < p-3 by omega))] at h
  rw [LatinPhase.regular_count hp, mul_comm]
  exact h

end LatinDisc
