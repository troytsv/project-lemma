module

public import Lemma039.Jordan
public import Lemma039.Residues
public import Lemma039.LatinSpec
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! The unaltered unordered-pair score. Each prime threshold may depend
on m, the copy count and the tolerance. -/
open LatinRectangle LatinPhase
noncomputable section
namespace LatinSelect

def score {k n : ℕ} (L : Rectangle k n) : ℝ :=
  (imbalance L : ℝ) / (n : ℝ)^3

theorem score_nonneg {k n : ℕ} (L : Rectangle k n) : 0 ≤ score L := by
  have h : 0 ≤ imbalance L := by
    unfold imbalance
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro v _
    split
    · exact abs_nonneg _
    · exact le_refl _
  exact div_nonneg (by exact_mod_cast h) (by positivity)

def cutoff : ℝ := 6 / Real.pi ^ 2

/-- Witness form of (14), with the full constant 5BD/(3C²). -/
def CopyRate : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ D : ℕ, D ≤ m^2 → ∀ ε : ℝ, 0 < ε →
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → 5 ≤ p →
    ∃ L : Rectangle (B m * ((p-1)/2)) ((m^2 + D) * ((p-1)/2)),
      score L ≤ 5 * (B m : ℝ) * D / (3 * ((m^2 + D : ℕ) : ℝ)^2) + ε

/-- Additional input for exact rational rays by restriction.
    It has C < m², so it is separate from (14). -/
def RestrictionRate : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ C : ℕ, B m < C → C < m^2 →
  ∃ K : ℝ, 0 < K ∧ ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → 5 ≤ p →
    let n := C * ((p-1)/2)
    ∃ L : Rectangle (B m * ((p-1)/2)) n,
      (imbalance L : ℝ) ≤ K * (n : ℝ)^2 * Real.sqrt n * (Real.log n)^4

end LatinSelect
end
