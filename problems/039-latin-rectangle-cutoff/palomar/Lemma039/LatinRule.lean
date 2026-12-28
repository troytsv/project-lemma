module

public import Lemma039.LatinStationary

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinCalibration

def poly (a b c t : ℝ) := a + b*t + c*t^2
def prim (a b c t : ℝ) := a*t + b*t^2/2 + c*t^3/3
def tail (x : ℝ) (f : ℝ → ℝ) (t : ℝ) := if x ≤ t then f t else 0

/-- A positive quadrature on the open interval, exact on each quadratic
    cut at one of a prescribed finite collection of thresholds. -/
structure Rule (S : Finset ℝ) where
  val : (ℝ → ℝ) →ₗ[ℝ] ℝ
  norm : ∀ (f : ℝ → ℝ) (B : ℝ), (∀ t, 0 < t → t < 1 → |f t| ≤ B) → |val f| ≤ B
  moment : ∀ x ∈ S, 0 ≤ x → x ≤ 1 → ∀ a b c,
    val (tail x (poly a b c)) = prim a b c 1 - prim a b c x

/-- Quantile and distribution function paired on the unit interval. -/
structure Quantile (F g : ℝ → ℝ) : Prop where
  left : F 0 = 0
  right : F 1 = 1
  slopes : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    (v-u)/2 ≤ F v - F u ∧ F v - F u ≤ 2*(v-u)
  inv : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ g u ∧ g u ≤ 1 ∧ F (g u) = u

end LatinCalibration
end
