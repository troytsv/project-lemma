module

public import Lemma039.LatinRefSlack
public import Lemma039.LatinLawJoin

@[expose] public section

/-! The reference pad for deterministic repair is separate from the
displacement in the finite variance calculation. -/
open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinBridge

def spread (E : Type) [Fintype E] : ℝ :=
  (Fintype.card E:ℝ)*midPrice (lipK E) (marginN E)/2 + ((Fintype.card E:ℝ)-1)/2

/-- One common choice per row. Ties may be ordered either way.
The finite input does not contain a bound for a Latin rectangle. -/
def RawAt {E : Type} [Fintype E] [DecidableEq E] {m p k n : ℕ} [NeZero m]
    {T : Finset (ZMod p)} (τ : E → E) (z : E → H m) (r : Fin k ≃ ↥(rows m T))
    (c : Fin n ≃ ↥(symbols E T)) (J : ℝ) : Prop :=
  ∃ (draw : Fin k → E × Bool) (P : LatinGrid.Layout k n),
    LatinRef.Ordered z (fun i => maps p τ (draw i)) r c P ∧
    (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3*J + (k:ℝ)*n*(Fintype.card E:ℝ)^2/2 +
      2*spread E*Real.sqrt k*(n.choose 2:ℝ)

/-- Joined output used only for the direct application. -/
def OrderedInput (E : Type) [Fintype E] [Nonempty E] [DecidableEq E]
    (m : ℕ) [NeZero m] : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime],
    N ≤ p → 5 ≤ p → cutoff E ≤ width p →
    ∀ τ : E → E, Function.Involutive τ → ∀ z : E → H m, (∀ a, z (τ a) = -z a) →
    ∀ T : Finset (ZMod p), Transversal T → ∀ k n : ℕ,
    ∀ (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)),
      RawAt τ z r c (LatinLaw.aliasPrice z + η)

end LatinBridge
end
