module

public import Lemma039.LatinGrowthRetained

@[expose] public section

/-! Only the scaled, signed second moment is a hypothesis. In particular,
an independent sample or a bound at a differently chosen layout does not suffice. -/
open Finset LatinPhase LatinGrowth
noncomputable section
namespace LatinActual

def Signed {k N : ℕ} (P : LatinGrid.Layout k N) (m p : ℕ) (G : ℝ) : Prop :=
  (m:ℝ)*p*energy P ≤ 9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*G^2*LatinDisc.levels p^2

/-- Uniform sufficient interface, specialized to the class systems and sizes
consumed below. No restriction on the tie witness beyond the retained order. -/
def Producer (G : ℝ) : Prop :=
  ∀ (m p C : ℕ) [NeZero m] [Fact p.Prime],
    2 ≤ m → 5 ≤ p → m^96 ≤ p → B m < C → C ≤ 2*m^2 →
    ∀ U : Pack m C,
      let : Fintype U.E := U.finite
      let : Nonempty U.E := U.ne
      let : DecidableEq U.E := U.decEq
      ∀ T : Finset (ZMod p), Transversal T →
      ∀ (r : Fin (height m p) ≃ ↥(rows m T)) (c : Fin (full C p) ≃ ↥(symbols U.E T))
        (draw : Fin (height m p) → U.E × Bool) (P : LatinGrid.Layout (height m p) (full C p)),
      LatinRef.Ordered U.z (fun i => LatinCalibration.maps p U.τ (draw i)) r c P →
      Signed P m p G

theorem signed_units {k N : ℕ} (P : LatinGrid.Layout k N) (hk : 0 < k) (hN : 3 ≤ N)
    (m p : ℕ) (G : ℝ) :
    Signed P m p G ↔ (m:ℝ)*p*moment P ≤ G^2*LatinDisc.levels p^2 := by
  unfold Signed
  rw [← signed_iff P hk hN m p, ← mul_assoc]

end LatinActual
end
