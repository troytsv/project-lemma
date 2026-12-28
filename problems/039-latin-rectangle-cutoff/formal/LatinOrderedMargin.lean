import LatinOrderedWire

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinOrdered.Probe

/-- Interface check only. Supply the remaining repair hypotheses explicitly.
    We do not choose the margin, window size or exponent here. -/
theorem repair_check {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    {m p k n q s t : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
    {τ : E → E} (ht : Function.Involutive τ) (large : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin n ≃ ↥(symbols E T))
    {J : ℝ} (w : LatinBridge.RawAt τ z r c J)
    {δ : ℝ} (hδ : 0 ≤ δ) (big : lipK E ^ 2 ≤ δ^2*width p)
    (gap : (q:ℝ)*LatinRef.rate m E (1+δ) ≤ q-1)
    (space : 3*(4*(B m:ℝ)+2*LatinRef.pad E (marginN E)) ≤ 131072*(q:ℝ)*s)
    (hq : 2 ≤ q) (hs : 0 < s) (hw : 4*LatinGrid.width q s ≤ n)
    (hn : n ≤ 2^(6*s-1)) (ht' : 0 < t) (hk : k ≤ t^2) :
    ∃ (P : LatinGrid.Layout k n) (R : LatinRectangle.Rectangle k n),
      (LatinGrid.raw P:ℝ) ≤ (n:ℝ)^3*J + (k:ℝ)*n*(Fintype.card E:ℝ)^2/2 +
        2*drift E*Real.sqrt k*(n.choose 2:ℝ) ∧
      LatinRepair.Good P R t (LatinGrid.width q s) := by
  obtain ⟨draw,P,ord,hi⟩ := w
  obtain ⟨R,hr⟩ := LatinRef.repair_with_margin ht large z neg hT r c draw P ord
    hδ big gap space hq hs hw hn ht' hk
  exact ⟨P,R,hi,hr⟩

end LatinOrdered.Probe
end
