module

public import Lemma039.LatinRealizeBoard
public import Lemma039.LatinRealizeUnpack

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize

theorem size_eq {A : Type*} {U : Finset A} {n : ℕ} (e : Fin n ≃ ↥U) : U.card = n := by
  simpa only [Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr e).symm

variable {I E : Type*} [Fintype I] [Fintype E] {m p k n : ℕ}
  [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}

def pull (z : E → H m) (g : I → E → ℝ → ℝ) (R : Fin k ≃ ↥(rows m T))
    (C : Fin n ≃ ↥(symbols E T)) (r : Fin k) (i : I) (x : Fin n) : ℝ :=
  rowKey z (g i) (R r).val (C x).val

variable [DecidableEq E]

theorem observation_total (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)
    (R : Fin k ≃ ↥(rows m T)) (C : Fin n ≃ ↥(symbols E T)) (x y : Fin n) :
    (∑ r, observed μ (pull z g R C r) x y) =
      (k:ℝ)*n*observation μ z g T (C x) (C y) := by
  let obs (q : H m × ZMod p) := ∑ i, μ.w i *
    |rowMid T z (g i) q (C x) - rowMid T z (g i) q (C y)|
  have hr (r : Fin k) : observed μ (pull z g R C r) x y = n * obs (R r) := by
    rw [observed,avg]
    dsimp only [obs]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold midGap pull
    rw [row_mass z (g i) (R r) C x, row_mass z (g i) (R r) C y,
      ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    ring
  simp_rw [hr]
  rw [← mul_sum, enum_sum R obs]
  change (n:ℝ)*(∑ q ∈ rows m T, obs q) =
    (k:ℝ)*n*((∑ q ∈ rows m T, obs q)/((rows m T).card:ℝ))
  have hc := size_eq R
  rw [hc]
  by_cases hk : k = 0
  · rw [card_eq_zero.mp (hc.trans hk),hk,sum_empty]
    simp
  · have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp

theorem actual_error (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)
    (R : Fin k ≃ ↥(rows m T)) (C : Fin n ≃ ↥(symbols E T))
    (x y : Fin n) (hne : x ≠ y) :
    |(∑ r, observed μ (pull z g R C r) x y) - (k:ℝ)*(n+1)/3| =
      (k:ℝ)*n*pairDeviation μ z g T (C x) (C y) := by
  have h : (C x).val ≠ (C y).val := fun h => hne (C.injective (Subtype.ext h))
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt))
  rw [observation_total, pairDeviation, ite_eq_right h, size_eq C, target]
  have e : (k:ℝ)*(n+1)/3 = (k:ℝ)*n*(((n:ℝ)+1)/(3*n)) := by field_simp
  rw [e,← mul_sub,abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*n)]

theorem bill_eq (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ)
    (R : Fin k ≃ ↥(rows m T)) (C : Fin n ≃ ↥(symbols E T)) :
    midpointBill μ (pull z g R C) = (n:ℝ)^3 * midBill μ z g T := by
  have ht := pair_sum C (pairDeviation μ z g T) (fun x => by simp [pairDeviation])
  rw [midpointBill,midBill, size_eq C, size_eq R, ← ht]
  have h := sum_congr (s₁ := darts n) rfl (fun e he =>
    actual_error μ z g R C e.1 e.2 (mem_filter.mp he).2)
  rw [h, ← mul_sum]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp


end LatinRealize
