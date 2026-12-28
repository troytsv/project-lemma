module

public import Lemma039.Center

@[expose] public section

open Finset
noncomputable section
namespace LatinPhase

variable {E : Type*} [Fintype E] [DecidableEq E] {m p : ℕ} [NeZero m] [Fact p.Prime]
  {T : Finset (ZMod p)} {x y : ZMod p}

def productMean (D : H m → ZMod p → ZMod p → ℝ) :=
  rowMean m (fun b => squareMean (D b))

def variation (D : H m → ZMod p → ZMod p → ℝ) (a c : H m) (r : ZMod p) :=
  rowMean m (fun b =>
    lineMean r (fun s t => D b s t - raw (theta b a) (theta b c) s t) -
      squareMean (fun s t => D b s t - raw (theta b a) (theta b c) s t))

def biasError (a c : H m) (r : ZMod p) :=
  rawLine r a c - rawSquare p a c - indicator a c / width p

def calibrationError (τ : E → E) (a c : E) (D : H m → ZMod p → ZMod p → ℝ) :=
  productMean D - (1/3 - 2*projection τ a c/(3*width p))

theorem variation_eq (D : H m → ZMod p → ZMod p → ℝ) (a c : H m) (r : ZMod p) :
    variation D a c r =
      (rowMean m (fun b => lineMean r (D b)) - rawLine r a c) -
        (productMean D - rawSquare p a c) := by
  simp only [variation, rawLine, rawSquare, productMean, lineMean, squareMean,
    lineSum, squareSum, sum_sub_distrib, sub_div, rowMean_sub]

theorem transfer_exact (hT : Transversal T) (hx : x ∈ T) (y : ZMod p)
    (τ : E → E) (z : E → H m) (a c : E)
    (D : H m → ZMod p → ZMod p → ℝ) (hD : symmetricData D) :
    rowDataMean m T (fun q => D q.1 (q.2*x) (q.2*y)) -
        (target (symbols E T).card + mismatch τ z a c / (3 * width p)) =
      calibrationError τ a c D + variation D (z a) (z c) (y/x) +
        biasError (z a) (z c) (y/x) := by
  rw [physical_to_line hT hx y D hD, ← cancellation_with_defect hT τ z a c,
    K_mean, variation_eq, calibrationError, biasError, indicator]
  ring

theorem bias_error_bound (hp : 5 ≤ p) {r : ZMod p} (hr : r ≠ 0) (h1 : r ≠ 1)
    (hn : r ≠ -1) (a c : H m) : |biasError a c r| ≤ 1/(width p)^2 := by
  have hw := sq_pos_of_pos (width_pos (Fact.out : p.Prime).one_lt)
  have h := class_regular_error hp hr h1 hn a c
  rw [abs_mul, abs_of_pos hw, mul_comm] at h
  exact (le_div_iff₀ hw).mpr h

/-- The two unproved estimates are isolated at their natural inputs.
    The change of distance is tested against the line-minus-product operator. -/
theorem transfer_bound (hp : 5 ≤ p) (hT : Transversal T)
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
    (τ : E → E) (z : E → H m) (a c : E)
    (D : H m → ZMod p → ZMod p → ℝ) (hD : symmetricData D) :
    |rowDataMean m T (fun q => D q.1 (q.2*x) (q.2*y)) -
        (target (symbols E T).card + mismatch τ z a c / (3*width p))| ≤
      |calibrationError τ a c D| + |variation D (z a) (z c) (y/x)| + 1/(width p)^2 := by
  obtain ⟨h₀,h₁,hn⟩ := hT.ratio hx hy hne
  rw [transfer_exact hT hx y τ z a c D hD]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (bias_error_bound hp h₀ h₁ hn _ _))

theorem transfer_coprime (hp : 5 ≤ p) (hT : Transversal T) (hc : p.Coprime m)
    {u v : H m × ZMod p} (hu : u ∈ symbols (H m) T) (hv : v ∈ symbols (H m) T)
    (hne : u ≠ v) (D : H m → ZMod p → ZMod p → ℝ) (hD : symmetricData D) :
    rowDataMean m T (fun q => D q.1 (q.2*u.2) (q.2*v.2)) - target (symbols (H m) T).card =
      calibrationError Neg.neg u.1 v.1 D + variation D u.1 v.1 (v.2/u.2) +
        indicator u.1 v.1 / (p*width p) := by
  have hx := (mem_product.mp hu).2
  have h := finite_full_remainder hp hT hc hu hv hne
  rw [show basicMean T u v = rawLine (v.2/u.2) u.1 v.1 from basic_line hT hx _ _ _] at h
  rw [physical_to_line hT hx v.2 D hD,calibrationError, variation_eq]
  linarith only [h]

end LatinPhase
end
