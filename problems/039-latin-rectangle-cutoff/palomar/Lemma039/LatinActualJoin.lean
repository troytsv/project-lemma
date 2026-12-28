module

public import Lemma039.LatinActualFinite
public import Lemma039.LatinActualProducer

@[expose] public section

/-! Price one actual width on the original order, assuming the signed
energy estimate only for the arrangement in that premise. -/
open Finset LatinPhase LatinGrowth LatinSelect LatinRectangle
noncomputable section
namespace LatinActual

def Meets (a η G : ℝ) (q : ℕ) {k n : ℕ} (R : Rectangle k n) : Prop :=
  LatinSelect.score R ≤ 2/3 * max (cutoff - a) 0 + η ∧
  (cutoff < a → (n:ℝ)*LatinSelect.score R^256 ≤ constant q G^256)

variable {a η G : ℝ} {m p q A : ℕ} [Fact p.Prime]

theorem as_quoted (f : Forecast a η G m p q A)
    (P : LatinGrid.Layout (height m p) (full (classes m a) p))
    (raw : rawScore P ≤ rawUpper m p (classes m a))
    (signed : Signed P m p G)
    {n : ℕ} (lo : forCeil (height m p) a ≤ n) (hi : n ≤ forFloor (height m p) a)
    (R : Rectangle (height m p) n)
    (h : LatinSelect.score R ≤ prediction P p q n) :
    Meets a η G q R := by
  have bound := f.for_layout P raw signed lo hi
  refine ⟨h.trans bound.1,fun above => ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (score_nonneg R) h 256)
    (Nat.cast_nonneg n)).trans (bound.2 above)

theorem from_order [NeZero m]
    (f : Forecast a η G m p q A) (U : Pack m (classes m a)) :
    let : Fintype U.E := U.finite
    let : Nonempty U.E := U.ne
    let : DecidableEq U.E := U.decEq
    let k := height m p
    let N := full (classes m a) p
    ∀ T : Finset (ZMod p), Transversal T →
    ∀ (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols U.E T))
      (draw : Fin k → U.E × Bool) (P : LatinGrid.Layout k N),
    LatinRef.Ordered U.z (fun i => LatinCalibration.maps p U.τ (draw i)) r c P →
    rawScore P ≤ rawUpper m p (classes m a) → Signed P m p G →
    ∀ n : ℕ, forCeil k a ≤ n → n ≤ forFloor k a → ColumnInput m p k N n q U.E →
    Realization P p q n (Meets a η G q) := by
  intro _ _ _ k N T hT r c draw P ord raw signed n lo hi col
  have st := f.1
  have hC : Fintype.card U.E ≤ 2*m^2 := U.card.trans_le st.above
  have cut := (coefficients U.E m st.mod_ge hC (primitive_le m)).1.trans
    (range_bounds st.mod_ge st.field st.large).1
  have w := st.widths
  exact finite U.inv cut U.z U.neg hT r c draw P ord w.k_pos (w.le.trans lo)
    (full_enough st) (hi.trans w.full_le) (w.control n lo hi).1 col _
    (as_quoted f P raw signed lo hi)

end LatinActual
end
