import NearLineEdgeHingeWide
import NearLineMiddleAnchorWing
namespace NearPass.Hinge.Parcel
open Interval NearRim Band Anchor
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1200000


open Hall
theorem minusOne (p : P x) (l : i≤x) (v : pop P i (x+1)%2=0) : pop P i x%2=1 := by
  rw [Gap.add _ (j:=x) (by omega) (by omega),popfull (l:=x) (by intro z u h;rwa [show z=x by omega])] at v
  omega

theorem pen (s : Size a c) (ll : LowLaw a c) (u : Extra a c r P) (d : P (2*a+(c-3))) :
    won a c (cut a c P (2*a-2)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have b := Hall.forced (i:=c-3) s u.toFrame d (by omega) (by omega) (by omega) (by omega)
  apply oneTest (t:=c-3) s ll (u.toFrame.keep (by omega))
    (survives (u.filled 0 u.pos) (by omega) (by omega)) (survives (u.high _ (by omega) (by omega))
      (by omega) (by omega)) (by omega)
  · unfold U; rw [cPop (by omega) (by omega)]
    apply minusOne b (by omega);rw [show a+(c-3)+1=a+(c-2) by omega];exact u.evenLow
  · unfold T; rw [cPop (by omega) (by omega)]
    apply minusOne d (by omega);rw [show 2*a+(c-3)+1=2*a+(c-2) by omega];exact u.short
  have e : H a c (cut a c P (2*a-2)) (c-3)+1=H a c P (c-3) :=
    dPop (by omega) (by omega) (by omega) (u.high _ (by omega) (by omega))
  unfold H at *
  rw [popfull (P:=P) (by intro z l h;exact u.high _ (by omega) h)] at e
  omega

theorem extra (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Extra a c r P) : Loss a c off P := by
  have := s.width;have := s.offset;have := s.even
  have hh := hallLaw s ll hl
  have ext : ExtendedELaw a c := extendedE s ll hl hh
  by_cases d : P (a+(c-2))
  case neg =>
    exact extraBase s ext u u.toFrame (by
      intro z p;have := u.bound _ p;unfold k at *
      by_cases w : z<2*a+(c-2)
      · exact w
      exact False.elim (d (Hall.forced s u.toFrame p (by omega) (by omega) (by omega) (by unfold k;omega))))
      (fun _ _ _=>Iff.rfl) (fun _ _ _=>Iff.rfl) (fun _=>u.high _ (by omega) (by omega))
      u.total (.inr (u.high _ (by omega) (by omega)))
  have f := LowC.lowQuiet s ll hl u.toFrame u.zero (fun _=>u.high _ (by omega) (by omega)) u.evenLow
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,q⟩
  by_cases l : x<a
  · exact f _ l ⟨p,q⟩
  by_cases z : x<a+(c-2)
  · exact extraCut s ext u (by omega) p z q
  by_cases e : x=a+(c-2)
  · subst x;exact (recursion.mp q).2 ⟨_,(extraPair s ext u (x:=2*a-1) d (by intro e;omega)
      (by omega) (by omega) (u.high _ (by omega) (by omega))).1⟩
  by_cases t : x<2*a
  · apply (recursion.mp q).2
    refine ⟨_,(extraPair s ext u d ?_ (by omega) t p).2⟩
    intro e w;subst x;exact pen s ll u w q
  have := u.bound _ p
  exact LowC.nearPair s hh u.toFrame (fun _ p=>.inl (u.bound _ p)) u.total u.upper
    (by omega) (by unfold k at *;omega) p (u.filled _ u.pos) q

#print axioms extra

end
end NearPass.Hinge.Parcel
