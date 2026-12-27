import NearLineMiddlePassC
import NearLineMiddlePassJoin
import NearLineMiddleLowCSpec
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Zone.xPair (s : Size a c) (f : Zone a c P) (mid : MiddleLaw a c) (d : P (3*a))
    (g : P (3*a-1)) : pair a c P (a+(c-2)) (3*a-1) := by
  have := s.width;have := s.offset;have := s.even
  let Q := duo a c P (a+(c-2)) (3*a-1)
  have low : ∀ z, 2*a≤z → z<2*a+(c-2) → Q z := fun z l u=>
    ⟨⟨f.C _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have far : ∀ z, 3*a≤z → z<3*a+(c-2) → Q z := by
    intro z l u
    have p : P z := by
      by_cases e : z=3*a
      · exact e.symm ▸ d
      exact f.fourth _ (by omega) (by omega)
    exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  have span : ∀ z, Q z → z<2*a+(c-2) ∨ 3*a+(c-2-(c-1))≤z ∧ z<3*a+(c-2) := by
    intro z k;have := k.1.2;have := k.2;unfold D at *;omega
  apply reverseB s (by omega) (by omega) (by omega) (f.C _ (by omega) (by omega)) g (by unfold D;omega)
  refine mid (P:=Q) (duoFrame f.toFrame (by omega) (by omega)) (Nat.le_refl _)
    (by unfold k;omega) (f.hitB s (by omega) (by omega)) (fun i h=>low _ (by omega) (by omega)) span ?_ ?_ ?_
  · unfold NearPass.T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull low,
      pop0 (l:=2*a+(c-2)) (by intro z i j p;have := span z p;omega)]
    omega
  · rw [popfull far];omega
  rw [pop0 (by intro z i j;omega)]

theorem initialZone (s : Size a c) (f : full a c P) : Zone a c P := by
  have := s.width;have := s.offset
  exact ⟨⟨⟨f.1,by omega,f.2.2⟩,(fullHigh s f).1⟩,
    fun z l u=>f.2.1 _ (by omega) (.inr (by omega)),
    fun z l u=>f.2.1 _ u (.inr (by omega))⟩

theorem afterZone {y : Bool} (s : Size a c) (f : After a c y P) : Zone a c P := by
  have := s.width;have := s.offset
  exact ⟨⟨f.stays,(afterHigh s f).1⟩,
    fun z l u=>(f.base _ (by omega)).mpr ⟨.inr (by omega),by unfold move D;split <;> omega⟩,
    fun z l u=>(f.base _ u).mpr ⟨.inr (by omega),by unfold move D;split <;> omega⟩⟩

structure Common (a c : Nat) : Prop where
  high : HighLaw a c
  hall : HallLaw a c
  one : BandOneLaw a c
  mid : MiddleLaw a c
  pt : ProtectedTarget a c
  lo : LowCLaw a c

theorem Zone.bWins (s : Size a c) (f : Zone a c P) (g : Common a c)
    (l : x<a) (p : P (3*a-1)) (z₀ : P (3*a-3)) (w : P (3*a-2) ∨ (0<x ∧ x<c-2 ∧ x%2=0 → False) ∧ x≠a-1) :
    ¬goodAt a c off P (a+x) := by
  have := s.width;have := s.offset;have := s.even
  by_cases t : (c-2)+(c-1)≤x ∧ x≤a-3
  · exact f.noMiddle s g.pt t.1 t.2
  rintro ⟨_,h⟩
  apply (recursion.mp h).2
  by_cases r : x=0
  · subst x;exact ⟨_,f.b0 s⟩
  by_cases r' : x=a-1
  · rw [show a+x=2*a-1 by omega] at h ⊢
    have m := w.resolve_right (fun k=>k.2 r')
    exact ⟨_,lastB s g.high g.hall f.toFrame (f.b s) m⟩
  by_cases j : x=a-2
  · rw [show a+x=2*a-2 by omega]
    exact ⟨_,penultimate s f.field f.base (f.b s)⟩
  by_cases u : x≤c-2
  · by_cases e : x%2=1
    · exact ⟨_,initialOdd s f.field f.base (f.b s) (by omega) (by omega) (by omega)⟩
    refine ⟨_,f.evenB s g.one (by omega) u (by omega) ?_⟩
    intro z d k
    by_cases t : z=3*a-1
    · exact t.symm ▸ p
    by_cases v : z=3*a-2
    · unfold NearPass.k at d
      exact v.symm ▸ w.resolve_right (fun q=>q.1 (by omega))
    by_cases m : z=3*a-3
    · exact m.symm ▸ z₀
    unfold NearPass.k at d
    exact f.C _ (by omega) (by omega)
  by_cases e : x%2=1
  · exact ⟨_,f.bOdd s g.hall (by omega) (by omega) e⟩
  exact ⟨_,(f.dPair s g.mid g.pt (j:=x) (x:=x-(c-1))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1⟩

end
end NearPass.Band
