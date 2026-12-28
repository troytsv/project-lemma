module

public import Lemma039.LatinActualRaw
public import Lemma039.LatinActualSpace
public import Lemma039.LatinActualSet

@[expose] public section

/-! The finite price on the particular permutation array that is shortened.
There is no replacement by an array of the same dimensions or raw price. -/
open Finset LatinPhase LatinCalibration LatinGrowth
noncomputable section
namespace LatinActual

variable {k N n p q : ℕ}

def prediction (P : LatinGrid.Layout k N) (p q n : ℕ) : ℝ :=
  estimate p q k N n (rawScore P) (Real.sqrt (moment P))

/-- Exact repair cost, not an envelope in terms of the strip width alone. -/
theorem pay {D : Finset (Fin N)} (P : LatinGrid.Layout k N)
    (e : LatinShort.Enum D n) (hk : 0 < k) (hn : 0 < n) (hN : 3 ≤ N)
    (loss : (N:ℝ)*LatinShort.loss P D ≤ 20*D.card*LatinShort.energy P)
    (R : LatinRectangle.Rectangle k n)
    (hr : LatinRepair.Good (LatinShort.shrink P e) R (varianceScale n)
      (LatinGrid.width q (step p))) :
    LatinSelect.score R ≤ prediction P p q n := by
  have hraw := priced P e hk hn hN loss
  have change := (Rat.cast_le (K:=ℝ)).mpr (abs_le.mp hr.2.2).2
  rw [Rat.cast_sub] at change
  have c := div_le_div_of_nonneg_right change (by positivity : 0 ≤ (n:ℝ)^3)
  rw [sub_div] at c
  refine (sub_le_iff_le_add'.mp c).trans ?_
  unfold prediction estimate
  exact add_le_add (hraw.trans (le_add_of_nonneg_right (by positivity))) le_rfl

/-- One deletion common to all rows, then an arbitrary shared naming.
The reported cost and the movement certificate concern the very same board. -/
def Realization (P : LatinGrid.Layout k N) (p q n : ℕ)
    (ok : LatinRectangle.Rectangle k n → Prop) : Prop :=
  ∃ D : Finset (Fin N), D.card = N-n ∧ Nonempty (LatinShort.Enum D n) ∧
    LatinShort.Prefix P D (prefixPrice p (N-n):ℝ) ∧
    (N:ℝ)*LatinQuick.pairLoss P D ≤ 20*D.card*LatinGrowth.energy P ∧
    ∀ e : LatinShort.Enum D n, ∃ R : LatinRectangle.Rectangle k n,
      LatinRepair.Good (LatinShort.shrink P e) R (varianceScale n) (LatinGrid.width q (step p)) ∧
      LatinSelect.score R ≤ prediction P p q n ∧ ok R

theorem Realization.witness {P : LatinGrid.Layout k N}
    {ok : LatinRectangle.Rectangle k n → Prop} (r : Realization P p q n ok) :
    ∃ R : LatinRectangle.Rectangle k n, LatinSelect.score R ≤ prediction P p q n ∧ ok R := by
  obtain ⟨_,_,⟨e⟩,_,_,h⟩ := r
  obtain ⟨R,_,rest⟩ := h e
  exact ⟨R,rest⟩

theorem finite {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {τ : E → E}
    {m : ℕ} [NeZero m] [Fact p.Prime] {T : Finset (ZMod p)}
    (ht : Function.Involutive τ) (hp : LatinCalibration.cutoff E ≤ width p)
    (z : E → H m) (neg : ∀ a, z (τ a) = -z a) (hT : Transversal T)
    (r : Fin k ≃ ↥(rows m T)) (c : Fin N ≃ ↥(symbols E T))
    (draw : Fin k → E × Bool) (P : LatinGrid.Layout k N)
    (order : LatinRef.Ordered z (fun i => maps p τ (draw i)) r c P)
    (hk : 0 < k) (hn : k ≤ n) (hN : 3 ≤ N) (le : n ≤ N) (s : 2*(N-n) ≤ N)
    (col : ColumnInput m p k N n q E)
    (ok : LatinRectangle.Rectangle k n → Prop)
    (test : ∀ R, LatinSelect.score R ≤ prediction P p q n → ok R) :
    Realization P p q n ok := by
  obtain ⟨D,hD,ne,pref,loss,pair⟩ := select P le s col.exponent
  refine ⟨D,hD,ne,pref,pair,?_⟩
  intro e
  obtain ⟨R,good⟩ := room ht hp z neg hT r c draw P order e (hk.trans_le hn) hk pref col
  have price := pay P e hk (hk.trans_le hn) hN loss R good
  exact ⟨R,good,price,test R price⟩

end LatinActual
end
