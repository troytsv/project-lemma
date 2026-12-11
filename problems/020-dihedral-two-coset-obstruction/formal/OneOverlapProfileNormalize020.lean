import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic

open scoped BigOperators

namespace OneOverlap020.ProfileNormalization

variable {p : ℕ} [Fact p.Prime]

/-- Pull back both quotient profiles along multiplication by the same unit. This
corresponds to the physical dilation by the inverse unit. -/
def dilate (u : (ZMod p)ˣ) (a : ZMod p → ℕ) (j : ZMod p) : ℕ :=
  a ((u : ZMod p) * j)

def convolution (a b : ZMod p → ℕ) (j : ZMod p) : ℕ :=
  ∑ i, a i * b (j-i)

def exactCross (a b : ZMod p → ℕ) : Prop :=
  ∀ j, convolution a b j = p + if j = 0 then 1 else 0

/-- The necessary pointwise rotation bound of centered physical factors. -/
def pointwiseParity (size : ℕ) (a b : ZMod p → ℕ) : Prop :=
  ∀ j, 2 * (p - if j = 0 then 1 else 0) + (if j = 0 then size + 1 else 0) ≤
    convolution a a j + convolution b b j + a (j / 2) + b (j / 2)

@[simp] theorem dilate_zero (u : (ZMod p)ˣ) (a : ZMod p → ℕ) :
    dilate u a 0 = a 0 := by
  simp [dilate]

@[simp] theorem sum_dilate (u : (ZMod p)ˣ) (a : ZMod p → ℕ) :
    ∑ j, dilate u a j = ∑ j, a j := by
  exact Equiv.sum_comp (Equiv.mulLeft₀ (u : ZMod p) u.ne_zero) a

theorem symmetric_dilate (u : (ZMod p)ˣ) (a : ZMod p → ℕ) (h : ∀ j, a (-j) = a j) :
    ∀ j, dilate u a (-j) = dilate u a j := by
  intro j
  simp [dilate, h]

theorem bounded_dilate (u : (ZMod p)ˣ) (a : ZMod p → ℕ) (bound : ℕ)
    (h : ∀ j, a j ≤ bound) : ∀ j, dilate u a j ≤ bound :=
  fun j ↦ h ((u : ZMod p) * j)

/-- Reindexing the cyclic sum exhibits exact covariance of convolution. -/
theorem convolution_dilate (u : (ZMod p)ˣ) (a b : ZMod p → ℕ) (j : ZMod p) :
    convolution (dilate u a) (dilate u b) j = convolution a b ((u : ZMod p) * j) := by
  simp only [convolution, dilate, mul_sub]
  exact Equiv.sum_comp (Equiv.mulLeft₀ (u : ZMod p) u.ne_zero)
    (fun i ↦ a i * b ((u : ZMod p) * j - i))

theorem exactCross_dilate (u : (ZMod p)ˣ) (a b : ZMod p → ℕ) (h : exactCross a b) :
    exactCross (dilate u a) (dilate u b) := by
  intro j
  rw [convolution_dilate]
  simpa only [mul_eq_zero, Units.ne_zero, false_or] using h ((u : ZMod p) * j)

theorem pointwiseParity_dilate (u : (ZMod p)ˣ) (size : ℕ) (a b : ZMod p → ℕ)
    (h : pointwiseParity size a b) : pointwiseParity size (dilate u a) (dilate u b) := by
  intro j
  change 2 * (p - if j = 0 then 1 else 0) + (if j = 0 then size + 1 else 0) ≤
    convolution (dilate u a) (dilate u a) j + convolution (dilate u b) (dilate u b) j +
      dilate u a (j / 2) + dilate u b (j / 2)
  rw [convolution_dilate, convolution_dilate]
  have hhalf : (u : ZMod p) * (j / 2) = ((u : ZMod p) * j) / 2 := by
    simp [div_eq_mul_inv, mul_assoc]
  simpa only [pointwiseParity, mul_eq_zero, Units.ne_zero, false_or, dilate, hhalf] using
    h ((u : ZMod p) * j)

theorem exists_dilate_maximal_at_one (a : ZMod p → ℕ) :
    ∃ u : (ZMod p)ˣ, ∀ j : ZMod p, j ≠ 0 → dilate u a j ≤ dilate u a 1 := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.erase (0 : ZMod p)) a
    ⟨1, by simp⟩
  let u := Units.mk0 m (Finset.mem_erase.mp hm).1
  refine ⟨u, fun j hj ↦ ?_⟩
  have hmem : (u : ZMod p) * j ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨mul_ne_zero u.ne_zero hj, Finset.mem_univ _⟩
  simpa [dilate, u] using hmax ((u : ZMod p) * j) hmem

/-- Normalize a centered admissible pair by maximizing the first profile on row one.
Zero-row parity, masses and symmetry survive the same dilation. -/
theorem normalize_centered_profiles (a b : ZMod p → ℕ) (size : ℕ)
    (ha : ∀ j, a (-j) = a j) (hb : ∀ j, b (-j) = b j)
    (hc : exactCross a b) (hr : pointwiseParity size a b) :
    ∃ u : (ZMod p)ˣ,
      (∀ j : ZMod p, j ≠ 0 → dilate u a j ≤ dilate u a 1) ∧
      (∀ j, dilate u a (-j) = dilate u a j) ∧
      (∀ j, dilate u b (-j) = dilate u b j) ∧
      dilate u a 0 = a 0 ∧ dilate u b 0 = b 0 ∧
      (∑ j, dilate u a j) = ∑ j, a j ∧
      (∑ j, dilate u b j) = ∑ j, b j ∧
      exactCross (dilate u a) (dilate u b) ∧
      pointwiseParity size (dilate u a) (dilate u b) := by
  obtain ⟨u, hmax⟩ := exists_dilate_maximal_at_one a
  exact ⟨u, hmax, symmetric_dilate u a ha, symmetric_dilate u b hb, dilate_zero u a,
    dilate_zero u b, sum_dilate u a, sum_dilate u b, exactCross_dilate u a b hc,
    pointwiseParity_dilate u size a b hr⟩

#print axioms convolution_dilate
#print axioms exists_dilate_maximal_at_one
#print axioms normalize_centered_profiles

end OneOverlap020.ProfileNormalization
