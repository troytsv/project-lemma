module

public import Lemma039.LatinUniform

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinOrdered

variable {E : Type*} [Fintype E] [DecidableEq E] {m : ℕ}

/-- One reference for every calibration choice in a row. -/
def anchor (p : ℕ) [Fact p.Prime] (τ : E → E) (z : E → H m)
    (b : H m) (a : E) (s : ZMod p) : ℝ :=
  let v := score (theta b (z a)) s
  v - eps p * waveSum τ (LatinCalibration.root E) a v

def radius (E : Type*) [Fintype E] : ℝ := midPrice (lipK E) (marginN E)

variable [Nonempty E] [NeZero m] {p : ℕ} [Fact p.Prime] {τ : E → E}

/-- The calibrated maps meet the full-pool realization hypotheses independently
    of the probability law, the transversal and the row and column enumerations. -/
theorem data (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) :
    0 ≤ radius E ∧
    (∀ i, Compatible τ z (maps p τ i)) ∧
    (∀ i b (u : E × ZMod p), (tieCount (symbols E (LatinPhase.star p))
      (fun v => key z (maps p τ i) b v.1 v.2) u : ℝ) ≤ 2 * (Fintype.card E : ℝ)) ∧
    ∀ i, ∀ b ∈ L m, ∀ a, ∀ s : ZMod p, s ≠ 0 →
      |mid z (maps p τ i) b a s - anchor p τ z b a s| ≤ radius E / width p := by
  have bal (i : E × Bool) : Balanced (profile p (standard ht) (marginN E) i) (maps p τ i) :=
    balance ht (standard ht) (margin_pos E).le (ready (K := lipK E) (N := marginN E) hp) i
  refine ⟨?_, choice_sym p ht (standard ht) (marginN E) z neg,
    fun i b u => tie_cap (bal i) z b u, fun i b _ a s _ => expansion ht hp z i b a s⟩
  unfold radius midPrice LatinCalibration.scale lipK marginN LatinCalibration.root
  positivity

end LatinOrdered
end
