module

public import Lemma039.LatinShortOrdered
public import Lemma039.LatinShortPrice

@[expose] public section

/-! A single finite implication. The three-symbol estimate, the choice of
one deletion meeting both budgets and all parameter choices are inputs.
The output is a Latin rectangle, with costs in units of the final width cubed. -/
open Finset LatinPhase LatinCalibration LatinRef
noncomputable section
namespace LatinShort
variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {τ : E → E}
  {m p k N n q h t : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
  {D : Finset (Fin N)} {L : ℝ}

theorem physical {K C ε v : ℝ}
    (ht : Function.Involutive τ) (hp : cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k N)
    (order : Ordered z (fun i => maps p τ (draw i)) r c P)
    (e : Enum D n) (hn : 0 < n) (hk : 0 < k) (pref : Prefix P D L)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (A : (m:ℝ)*p*moment P ≤ K*N*((N-1:ℕ):ℝ)*((N-2:ℕ):ℝ))
    (balanced : (N:ℝ)*loss P D ≤ C^2*D.card*energy P)
    (budget : (D.card:ℝ)*K ≤ (m:ℝ)*p*ε^2)
    (density : (q:ℝ)*(rate m E (slope p (lipK E))*((N:ℝ)/n)) ≤ q-1)
    (space : 3*(4*(B m:ℝ) + 2*(rate m E (slope p (lipK E))*((N:ℝ)/n))*
      slack N n D.card L (pad E (marginN E))) ≤ 131072*(q:ℝ)*h)
    (hq : 2 ≤ q) (hh : 0 < h) (hw : 4*LatinGrid.width q h ≤ n) (hl : n ≤ 2^(6*h-1))
    (ht' : 0 < t) (hkt : k ≤ t^2)
    (htn : t^2 ≤ 4*n) (hv : 0 ≤ v) (hwv : (LatinGrid.width q h:ℝ)^2 ≤ v^2*n) :
    ∃ R : LatinRectangle.Rectangle k n,
      LatinRepair.Good (shrink P e) R t (LatinGrid.width q h) ∧
      (LatinRectangle.imbalance R:ℝ)/n^3 ≤
        ((N:ℝ)/n)^2 * ((LatinGrid.raw P:ℝ)/N^3) + C/2*((N:ℝ)/n)*((k:ℝ)/n)*ε +
          (160*v^2 + 12*v) := by
  obtain ⟨R, hg⟩ := ordered_repair ht hp z neg hT r c draw P order e hn hk pref
    density space hq hh hw hl ht' hkt
  have hkn : k ≤ n := by
    simpa using Fintype.card_le_of_injective _ (R.distinctColumns ⟨0,hn⟩)
  have cost := paid_repair (shrink P e) R hg hkn hn htn hv hwv
  have price := raw_price P e hk hn (NeZero.pos m) (Fact.out : p.Prime).pos
    hK hC hε A balanced budget
  exact ⟨R,hg,cost.trans (add_le_add_left price _)⟩

end LatinShort
end
