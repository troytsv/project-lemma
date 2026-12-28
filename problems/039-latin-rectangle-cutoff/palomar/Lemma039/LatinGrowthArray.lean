module

public import Lemma039.LatinGrowthPhysical
public import Lemma039.LatinGrowthPack
public import Lemma039.LatinGrowthLoss
public import Lemma039.LatinGrowthEnergy
public import Lemma039.LatinGrowthWidths

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinGrowth

def slope (m p : ℕ) (E : Type) [Fintype E] : ℝ :=
  LatinRef.rate m E (LatinRef.slope p (lipK E))

def slack (m p : ℕ) (E : Type) [Fintype E] : ℝ :=
  4*(B m:ℝ) + 2*slope m p E*LatinRef.pad E (marginN E)

def rawScore {k N : ℕ} (P : LatinGrid.Layout k N) : ℝ :=
  (LatinGrid.raw P:ℝ)/(N:ℝ)^3

theorem raw_real {k N : ℕ} (P : LatinGrid.Layout k N) : 0 ≤ rawScore P := by
  have t : 0 ≤ LatinGrid.raw P := by
    unfold LatinGrid.raw
    apply sum_nonneg
    intro x _
    apply sum_nonneg
    intro y _
    split
    · exact abs_nonneg _
    · exact le_rfl
  exact div_nonneg (by exact_mod_cast t) (by positivity)

variable {m C p : ℕ} [NeZero m]

/-- An ordered, unrepaired array. The energy identity is a readback,
    not an estimate for the triple moment. -/
def Arranged (p : ℕ) [Fact p.Prime] (A : Pack m C) : Prop :=
  let : Fintype A.E := A.finite
  let : Nonempty A.E := A.ne
  let : DecidableEq A.E := A.decEq
  let k := height m p
  let N := full C p
  ∃ μ : Law (A.E × Bool), ExactWeights μ ∧
    Estimates p A.τ A.z μ (maps p A.τ) (near A.E p) (bill A.E p)
      (LatinDisc.rate p (LatinLaw.bound A.E)) ∧
    ∃ T : Finset (ZMod p), Transversal T ∧
    ∃ (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols A.E T))
      (w : Fin k → (A.E × Bool) × Bool) (P : LatinGrid.Layout k N),
      (∀ i, 0 < μ.w (w i).1) ∧
      P = LatinRealize.realize (LatinRealize.pull A.z (maps p A.τ) r c) w ∧
      LatinRef.Ordered A.z (fun i => maps p A.τ (w i).1) r c P ∧
      rawScore P ≤ charge m C + 2^96 * loss m p ∧
      (∀ (x : Fin N) (a b : ℕ), a ≤ b → (LatinGrid.window P x a b:ℝ) ≤
        slope m p A.E*((b:ℝ)-a) + slack m p A.E) ∧
      9*(k:ℝ)^2 * orderedDeviation P = 2 * energy P

/-- No assumption on an unknown prime threshold for an already chosen class set. -/
theorem arranged [Fact p.Prime] (A : Pack m C) (hm : 2 ≤ m) (hp : 5 ≤ p)
    (small : m^96 ≤ p) (l : LatinDisc.levels p ^ 16 ≤ (m:ℝ))
    (lo : B m < C) (hi : C ≤ 2*m^2) : Arranged p A := by
  let : Fintype A.E := A.finite
  let : Nonempty A.E := A.ne
  let : DecidableEq A.E := A.decEq
  have card : Fintype.card A.E = C := A.card
  have lt : B m < Fintype.card A.E := by rw [card]; exact lo
  have le : Fintype.card A.E ≤ 2*m^2 := by rw [card]; exact hi
  obtain ⟨μ,rat,est,ok⟩ := physical hm hp small lt le A.inv A.z A.neg
  obtain ⟨T,hT⟩ := exists_transversal (p:=p) hp
  have sz : T.card = half p := by unfold half; have := hT.card; omega
  let r : Fin (height m p) ≃ ↥(rows m T) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,row_count,sz]; rfl)
  let c : Fin (full C p) ≃ ↥(symbols A.E T) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,symbol_count,sz,card]; rfl)
  obtain ⟨w,P,sup,defn,ord,_,_,_,raw,win⟩ := (ok T hT).2 _ _ r c
  have kpos : 0 < height m p :=
    Nat.mul_pos (B_pos (by omega)) (by unfold half; omega)
  refine ⟨μ,rat,est,T,hT,r,c,w,P,sup,defn,ord,?_,?_,energy_ordered P kpos⟩
  · have hcharge : LatinLaw.aliasPrice A.z = charge m C := A.price
    exact raw.trans (add_le_add hcharge.le (rate_dominated hm l))
  · intro x a b hab
    unfold slack slope
    rw [← add_assoc]
    exact win x a b hab

end LatinGrowth
end
