module

public import Lemma039.LatinOrderedCells
public import Lemma039.LatinOrderedPrice

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinOrdered

variable {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    {m p k n : ℕ} [NeZero m] [Fact p.Prime] {τ : E → E} {T : Finset (ZMod p)}

/-- All conclusions use one layout. The outer bit reverses ties and is not
    part of the argument to the calibration map. -/
def Produces (μ : Law (E × Bool)) (τ : E → E) (z : E → H m)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T)) (η : ℝ) : Prop :=
  ∃ (w : Fin k → (E × Bool) × Bool) (P : LatinGrid.Layout k n),
    (∀ i, 0 < μ.w (w i).1) ∧
    P = LatinRealize.realize (LatinRealize.pull z (maps p τ) r c) w ∧
    LatinRef.Ordered z (fun i => maps p τ (w i).1) r c P ∧
    (∀ i x, |((P i x).val:ℝ)+1/2-
      (n:ℝ)*LatinRealize.reference (anchor p τ z) r c i x| ≤ drift E) ∧
    (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3*midBill μ z (maps p τ) T +
      (k:ℝ)*n*(Fintype.card E:ℝ)^2/2 + 2*drift E*Real.sqrt k*(n.choose 2) ∧
    (LatinGrid.raw P:ℝ)/(n:ℝ)^3 < LatinLaw.aliasPrice z + η +
      (k:ℝ)*(Fintype.card E:ℝ)^2/(2*(n:ℝ)^2) +
      drift E*Real.sqrt k*((n:ℝ)-1)/(n:ℝ)^2

theorem finite (ht : Function.Involutive τ) (large : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (μ : Law (E × Bool))
    (hT : Transversal T) (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    {η : ℝ} (hj : |midBill μ z (maps p τ) T - LatinLaw.aliasPrice z| < η) :
    Produces μ τ z r c η := by
  obtain ⟨w,P,hpos,he,ho,hd,hi⟩ := at_law ht large z neg μ hT r c
  have hn : 0 < n := by
    rw [← LatinRealize.size_eq c, symbol_count]
    exact Nat.mul_pos Fintype.card_pos hT.positive
  exact ⟨w,P,hpos,he,ho,hd,hi,normalize P hn hi hj⟩

end LatinOrdered
end
