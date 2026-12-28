module

public import Lemma039.LatinActualJoin

@[expose] public section

/-! The array is chosen before either width, and the raw price retains
the positive contribution of copies at equality. -/
open Finset LatinPhase LatinGrowth LatinSelect
noncomputable section
namespace LatinActual

/-- One layout with the raw estimate and signed estimate, for every required width. -/
def Ready (a η G : ℝ) (m p q : ℕ) : Prop :=
  let k := height m p
  let C := classes m a
  let N := full C p
  ∃ P : LatinGrid.Layout k N, rawScore P ≤ rawUpper m p C ∧ Signed P m p G ∧
    ∀ n : ℕ, forCeil k a ≤ n → n ≤ forFloor k a →
      Realization P p q n (Meets a η G q)

variable {a η G : ℝ} {m p q A : ℕ} [Fact p.Prime]

theorem arrange (f : Forecast a η G m p q A) (supply : Producer G) :
    Ready a η G m p q := by
  have st := f.1
  let : NeZero m := ⟨by have := st.mod_ge; omega⟩
  obtain ⟨U,ordered,col⟩ := st.data
  let : Fintype U.E := U.finite
  let : Nonempty U.E := U.ne
  let : DecidableEq U.E := U.decEq
  obtain ⟨_,_,_,T,hT,r,c,w,P,_,_,order,raw,_,_⟩ := ordered
  let draw := fun i => (w i).1
  have signed := supply m p _ st.mod_ge st.field st.large st.below st.above U T hT r c draw P order
  exact ⟨P,raw,signed,fun n lo hi =>
    from_order f U T hT r c draw P order raw signed n lo hi (col n lo hi)⟩

end LatinActual
end
