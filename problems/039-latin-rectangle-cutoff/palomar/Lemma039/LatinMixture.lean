module

public import Lemma039.LatinCalibrated
public import Lemma039.LatinMidpoint

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

variable {I : Type*} [Fintype I] {E : Type*} [Fintype E]
  {m p : ℕ} [NeZero m] [Fact p.Prime]

theorem law_mean {U : Type*} (μ : Law I) (A : Finset U) (f : U → I → ℝ) (d : ℝ) :
    (∑ x ∈ A, ∑ i, μ.w i * f x i) / d = ∑ i, μ.w i * ((∑ x ∈ A, f x i) / d) := by
  rw [sum_comm]
  simp only [← mul_sum,← mul_div_assoc,← sum_div]

theorem law_square (μ : Law I) (D : I → ZMod p → ZMod p → ℝ) :
    squareMean (fun s t => ∑ i, μ.w i * D i s t) = ∑ i, μ.w i * squareMean (D i) := by
  simp only [← nested, sMean]
  rw [show (fun s => (∑ t ∈ LatinPhase.star p, ∑ i, μ.w i * D i s t) / width p) =
    (fun s => ∑ i, μ.w i * ((∑ t ∈ LatinPhase.star p, D i s t) / width p)) from
      funext (fun s => law_mean μ _ (fun t i => D i s t) _)]
  exact law_mean μ _ _ _

theorem law_product (μ : Law I) (z : E → H m) (g : I → E → ℝ → ℝ) (a c : E) :
    productMean (p := p) (mixture μ z g a c) =
      ∑ i, μ.w i * productMean (p := p) (midDist z (g i) a c) := by
  have e (b : H m) : squareMean (p := p) (mixture μ z g a c b) =
      ∑ i, μ.w i * squareMean (p := p) (midDist z (g i) a c b) :=
    law_square μ (fun i => midDist z (g i) a c b)
  simp only [productMean,e,rowMean]
  exact law_mean μ _ _ _

variable [DecidableEq E]

theorem law_error (μ : Law I) (τ : E → E) (z : E → H m) (g : I → E → ℝ → ℝ) (a c : E) :
    calibrationError (p := p) τ a c (mixture μ z g a c) =
      ∑ i, μ.w i * calibrationError (p := p) τ a c (midDist z (g i) a c) := by
  simp only [calibrationError,law_product,mul_sub,sum_sub_distrib,law_const]

theorem combine_bound (p : ℕ) [Fact p.Prime] {x y z K N : ℝ}
    (main : |x - y - z| ≤ pairPrice K N * eps p / width p)
    (left : |y| ≤ 1/(3 * width p^2)) (right : |z| ≤ 1/(3 * width p^2)) :
    |x| ≤ totalPrice K N * eps p / width p := by
  have d := wide p
  have e : 1/(3 * width p^2) ≤ (1/3)*eps p / width p := by
    refine le_trans (le_of_eq (show 1/(3 * width p^2) =
        ((1/3)*(1/width p))/width p by ring)) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (width_inv p)
      (by norm_num)) d.le
  have price : totalPrice K N * eps p / width p =
      pairPrice K N * eps p / width p + 2*((1/3)*eps p / width p) := by
    unfold totalPrice pairPrice
    ring
  rw [price,abs_le]
  obtain ⟨u,v⟩ := abs_le.mp main
  obtain ⟨a,b⟩ := abs_le.mp (left.trans e)
  obtain ⟨c,d'⟩ := abs_le.mp (right.trans e)
  constructor <;> linarith only [u,v,a,b,c,d']

variable [Nonempty E] {τ : E → E} {N : ℝ}

/-- A single law is used for every class pair. No resetting the draw at the
    second argument of midDist and no choice of weights after observing a pair. -/
theorem simultaneous (ht : Function.Involutive τ) (f : Signal τ) (n : 0 < N)
    (large : (Fintype.card E:ℝ)*14 ≤ N) (hp : eps p * scale f.K N ≤ 1/2)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) :
    ∃ μ : Law (E × Bool), (Fraction N → ExactWeights μ) ∧
      (∀ a, |∑ i, μ.w i * err p z (choice p f N i) a| ≤ 1/(3 * width p^2)) ∧
      ∀ a c : E, |calibrationError (p := p) τ a c (mixture μ z (choice p f N) a c)| ≤
        totalPrice f.K N * eps p / width p := by
  obtain ⟨μ,rat,h⟩ := actual_law ht f n large hp z neg
  refine ⟨μ,rat,h,fun a c => combine_bound p ?_ (h a) (h c)⟩
  rw [law_error]
  have e := law_abs μ _ fun i => averaged_pair p f n.le i (balance ht f n.le hp i) z a c
  simp only [mul_sub,sum_sub_distrib] at e
  exact e

end LatinCalibration
end
