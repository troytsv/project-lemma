module

public import Lemma039.LatinEnergyIdentity
public import Lemma039.LatinSCBridge
public import Lemma039.LatinGrowthPhysical
public import Lemma039.LatinGrowthPack

@[expose] public section

open Finset LatinBetween LatinPhase LatinGrowth
noncomputable section
namespace LatinEnergy

variable {m p C k N : ℕ} [NeZero m] [Fact p.Prime]

/-- The comparison estimate uses exactly the given permutations. No support,
    sampling law, displacement estimate or choice of the order inside a tie. -/
theorem calibrated {E : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    {τ : E → E} {z : E → H m} {T : Finset (ZMod p)}
    (ht : Function.Involutive τ) (large : LatinCalibration.cutoff E ≤ width p)
    (hT : Transversal T) (hz : thin z) (hc : B m ≤ Fintype.card E)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols E T)) (draw : Fin k → E × Bool)
    (P : LatinGrid.Layout k N)
    (order : LatinRef.Ordered z (fun i => LatinCalibration.maps p τ (draw i)) r c P) :
    (m:ℝ)*p*energy P ≤
      9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*((2:ℝ)^20)^2 :=
  rescale P m p (LatinStrict.strict_calibrated ht large hT hz hc r c draw P order)

/-- Growth alone supplies the analytic cutoff. The first coordinate of
    each prescribed pair gives the common calibration of that row. -/
theorem without_levels (U : Pack m C) (hm : 2 ≤ m) (hp : 5 ≤ p)
    (band : m^96 ≤ p) (lo : B m ≤ C) (hi : C ≤ 2*m^2) :
    let : Fintype U.E := U.finite
    let : Nonempty U.E := U.ne
    let : DecidableEq U.E := U.decEq
    ∀ (T : Finset (ZMod p)), Transversal T →
      ∀ (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols U.E T))
        (w : Fin k → (U.E × Bool) × Bool) (P : LatinGrid.Layout k N),
        LatinRef.Ordered U.z (fun i => LatinCalibration.maps p U.τ (w i).1) r c P →
        (m:ℝ)*p*energy P ≤
          9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*((2:ℝ)^20)^2 := by
  let : Fintype U.E := U.finite
  let : Nonempty U.E := U.ne
  let : DecidableEq U.E := U.decEq
  dsimp only
  intro T hT r c w P order
  have card : Fintype.card U.E = C := U.card
  have top : Fintype.card U.E ≤ 2*m^2 := card.trans_le hi
  have bottom : B m ≤ Fintype.card U.E := lo.trans_eq card.symm
  have cut := (coefficients U.E m hm top (primitive_le m)).1
  have large := cut.trans (range_bounds hm hp band).1
  exact calibrated U.inv large hT U.fibres bottom r c (fun i => (w i).1) P order

end LatinEnergy
end
