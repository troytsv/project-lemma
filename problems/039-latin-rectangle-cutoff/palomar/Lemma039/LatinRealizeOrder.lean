module

public import Lemma039.LatinRealizeCalibrated

@[expose] public section

open LatinPhase
namespace LatinRealize

/-- The array and the draw remain coupled. This form can be used for any
    later column argument needing just the strict-key implications. -/
theorem ordered {I E : Type*} [Fintype E] {m p k n : ℕ} [NeZero m] {T : Finset (ZMod p)}
    (z : E → H m) (g : I → E → ℝ → ℝ) (R : Fin k ≃ ↥(rows m T))
    (C : Fin n ≃ ↥(symbols E T)) (w : Fin k → I × Bool) {P : LatinGrid.Layout k n}
    (hw : P = realize (pull z g R C) w) :
    ∀ r x y, rowKey z (g (w r).1) (R r).val (C x).val <
      rowKey z (g (w r).1) (R r).val (C y).val → P r x < P r y := by
  subst P
  intro r x y h
  exact layout_lt (f := pull z g R C r (w r).1) (w r).2 h

end LatinRealize
