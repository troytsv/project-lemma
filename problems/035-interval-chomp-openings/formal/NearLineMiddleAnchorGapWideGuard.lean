import NearLineMiddleAnchorGapWidePair
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Cool.gate (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Cool a c y P) :
    won a c (cut a c P (a+(y-2))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  let Q := duo a c P (a+(y-2)) (2*a+1)
  have roof : ∀ z,Q z → z<2*a+(y-2) := fun z p=>f.roof z p.1.1
  have b0 : Q a := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b0
  have b1 : Q (a+1) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b1
  have c0 : Q (2*a) := (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0
  have c1 : ¬Q (2*a+1) := fun p=>p.2 (.inl rfl)
  have g : pairs Q (2*a+2) (2*a+(y-2)) :=
    f.cp.byEq (by omega) fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)
  have d : pairs Q (2*a+2) (2*a+k a c) := by
    intro i l u e
    by_cases r : i<2*a+(y-2)
    · exact g i l r e
    exact iff_of_false (fun p=>by have := roof _ p;omega) (fun p=>by have := roof _ p;omega)
  apply done (survives (a:=a) (c:=c) f.c1 (by omega) (by omega))
  apply Pen.ret s ll hl tl ol (b:=1) (w:=2) (P:=Q)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),fun z p=>by have := roof z p;omega,
    rfl,by omega,by omega,?_,fun p=>f.last p.1.1,b0,c0,b1,?_,?_,?_,?_,?_,?_⟩
  · have n : above a (cut a c P (a+(y-2)))+1=above a P :=
      dPop (by omega) (by omega) (by omega) f.guard
    unfold above at *;unfold Q duo;rw [cPop (by omega) (.inr (by omega))];omega
  · intro _ _ _;omega
  · unfold U
    rw [popfull (fun z l u=>by rcases show z=a ∨ z=a+1 by omega with rfl|rfl <;> assumption)]
    omega
  · unfold H;rw [popEq (Q:=P) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))];exact f.high
  · intro i l u e
    have one : pop Q (2*a) (2*a+1)=1 := by rw [popfull (fun z _ _=>by rw [show z=2*a by omega];exact c0)];omega
    have two : pop Q (2*a) (2*a+2)=1 := by rw [pop,ite_eq_left (by omega),bit0 c1];omega
    unfold T at e
    have li : 2≤i := by
      by_cases n : i=1
      · subst i;omega
      omega
    rw [Gap.add _ (j:=2*a+2) (by omega) (by omega)] at e
    obtain ⟨_,_,_,p,q⟩:=arc (i:=2*a+i) (by omega) (by omega) (by omega) d (by omega)
    rw [show 2*a+i-1=2*a+(i-1) by omega] at p
    exact ⟨by omega,by omega,p,q,by omega,.inr (by omega)⟩
  · unfold F;rw [pop0 (fun z l _ p=>by have := roof z p;omega)]
  intro _ _ _ j r;have := roof _ r.2;omega
end
end NearPass.Anchor.Gap
