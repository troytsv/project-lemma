module

public import Lemma039.RateWire
public import Lemma039.LatinOrderedJoin

@[expose] public section

open Finset LatinPhase LatinCalibration
noncomputable section
namespace LatinOrdered

/-- Forget the support and displacement only after using the exact draw
    for the order and the exact layout for the bound. -/
theorem rawAt {E : Type} [Fintype E] [DecidableEq E]
    {m p k n : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
    {τ : E → E} {z : E → H m} {r : Fin k ≃ ↥(rows m T)}
    {c : Fin n ≃ ↥(symbols E T)} {μ : Law (E × Bool)} {η : ℝ}
    (hj : |midBill μ z (maps p τ) T - LatinLaw.aliasPrice z| < η)
    (hw : Produces μ τ z r c η) :
    LatinBridge.RawAt τ z r c (LatinLaw.aliasPrice z + η) := by
  obtain ⟨w,P,_,_,ho,_,hi,_⟩ := hw
  have hj' : midBill μ z (maps p τ) T ≤ LatinLaw.aliasPrice z + η := by
    linarith only [(abs_lt.mp hj).2]
  exact ⟨fun i => (w i).1,P,ho,hi.trans
    (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hj'
      (by positivity : 0 ≤ (n:ℝ)^3)) _) _)⟩

/-- Exact interface for the rate calculation. Both field size conditions
    follow from the chosen threshold already. -/
theorem bridge (E : Type) [Fintype E] [Nonempty E] [DecidableEq E] (m : ℕ) [NeZero m] :
    LatinBridge.OrderedInput E m := by
  intro η hη
  obtain ⟨N,_,hN⟩ := small E m hη
  refine ⟨N,?_⟩
  intro p _ hp _ _ τ ht z neg T hT k n r c
  obtain ⟨_,_,_,allT⟩ := (hN p hp).2 τ ht z neg
  obtain ⟨hj,_,allP⟩ := allT T hT
  exact rawAt hj (allP k n r c)

end LatinOrdered
end
