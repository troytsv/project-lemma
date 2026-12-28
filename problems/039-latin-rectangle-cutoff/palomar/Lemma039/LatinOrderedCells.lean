module

public import Lemma039.LatinOrderedData
public import Lemma039.LatinRefOrder
public import Lemma039.LatinRealizeOrder

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinOrdered

/-- Column displacement in the raw-score estimate. The reference used
    for the deterministic repair can be different. -/
def drift (E : Type*) [Fintype E] : ℝ :=
  (Fintype.card E:ℝ) * radius E / 2 + ((Fintype.card E:ℝ) - 1)/2

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
  {m p k n : ℕ} [NeZero m] [Fact p.Prime] {τ : E → E} {T : Finset (ZMod p)}

/-- One array and one supported draw. The second component of w is a tie
    bit. The order for repair uses the entire first component of w. -/
theorem at_law (ht : Function.Involutive τ) (large : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (μ : Law (E × Bool))
    (hT : Transversal T) (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) :
    ∃ (w : Fin k → (E × Bool) × Bool) (P : LatinGrid.Layout k n),
      (∀ i, 0 < μ.w (w i).1) ∧
      P = LatinRealize.realize (LatinRealize.pull z (maps p τ) r c) w ∧
      LatinRef.Ordered z (fun i => maps p τ (w i).1) r c P ∧
      (∀ i x, |((P i x).val:ℝ)+1/2-
        (n:ℝ)*LatinRealize.reference (anchor p τ z) r c i x| ≤ drift E) ∧
      (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3*midBill μ z (maps p τ) T +
        (k:ℝ)*n*(Fintype.card E:ℝ)^2/2 + 2*drift E*Real.sqrt k*(n.choose 2) := by
  obtain ⟨ha,hc,hb,hu⟩ := data ht large z neg
  obtain ⟨_,P,⟨w,hw,he⟩,hD,hI⟩ :=
    LatinRealize.from_pool μ z (maps p τ) r c (anchor p τ z) ha hc hT hb hu
  exact ⟨w,P,hw,he,LatinRealize.ordered z (maps p τ) r c w he,hD,hI⟩

end LatinOrdered
end
