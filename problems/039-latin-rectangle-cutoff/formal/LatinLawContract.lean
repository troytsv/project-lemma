import LatinLawJoin
import LatinLawLiteral

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinLaw.Checks

/-- Monomorphic reader check through the independently written physical sum.
    The regular-slope inequality uses the very law in the population bound. -/
theorem finite_read (E : Type) [Fintype E] [Nonempty E] [DecidableEq E]
    (m p : ℕ) [NeZero m] [Fact p.Prime] (τ : E → E) (z : E → H m)
    (ht : Function.Involutive τ) (neg : ∀ a, z (τ a) = -z a)
    (hp : 5 ≤ p) (large : cutoff E ≤ width p) :
    ∃ μ : Law (E × Bool), (∀ i, ∃ q : ℚ, (q:ℝ) = μ.w i) ∧
      (∀ a c, ∑ r ∈ regular p, |variation (mixture μ z (maps p τ) a c) (z a) (z c) r| ≤
        ((p-3:ℕ):ℝ) * LatinDisc.rate p (bound E)) ∧
      ∀ T : Finset (ZMod p), (0 ∉ T ∧ ∀ x : ZMod p, x ≠ 0 → (x ∈ T ↔ -x ∉ T)) →
        let U : ℝ := (((univ : Finset E) ×ˢ univ).filter
          (fun ac : E × E => ac.1 ≠ ac.2 ∧ z ac.1 = z ac.2)).card
        |Literal.actual μ z (maps p τ) T - B m * U / (3 * (Fintype.card E : ℝ)^2)| ≤
          factor E m * (width p * LatinDisc.rate p (bound E)) := by
  obtain ⟨μ,rat,h,a⟩ := population ht hp large z neg
  refine ⟨μ,rat,?_,?_⟩
  · rw [← regular_count hp]
    exact h.changed
  · intro T hT
    have f := (a T ⟨hT.1,hT.2⟩).2
    rw [aliasPrice,alias_count] at f
    rw [Literal.actual_eq]
    exact f

theorem limit_read (E : Type) [Fintype E] [Nonempty E] [DecidableEq E]
    (m : ℕ) [NeZero m] (η : ℝ) (pos : 0 < η) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p →
    ∀ τ : E → E, Function.Involutive τ → ∀ z : E → H m, (∀ a, z (τ a) = -z a) →
    ∃ μ : Law (E × Bool), (∀ i, ∃ q : ℚ, (q:ℝ) = μ.w i) ∧
      ∀ T : Finset (ZMod p), Transversal T →
      |Literal.actual μ z (maps p τ) T - aliasPrice z| < η := by
  obtain ⟨N,n,h⟩ := small E m pos
  refine ⟨N,n,fun p _ a τ ht z neg => ?_⟩
  obtain ⟨μ,rat,_,fin⟩ := h p a τ ht z neg
  exact ⟨μ,rat,fun T hT => by rw [Literal.actual_eq]; exact fin T hT⟩

end LatinLaw.Checks
end
