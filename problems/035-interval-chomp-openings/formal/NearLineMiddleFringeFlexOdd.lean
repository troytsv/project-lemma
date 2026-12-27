import NearLineMiddleFringeFlexLast
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex
theorem Arc.oddHigh (s : Size a c) (tl : TwoRowsLaw a c) (f : Arc a c r u P)
    (o : r%2=1) (l : a+(c-2)≤i) (v : i<2*a) (p : P i) (e:F a c (cut a c P i)%2=0) :
    pair a c P i (2*a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  let Q := duo a c P i (2*a)
  have q : P (2*a) := (f.row _ (by omega) (by omega)).mpr (by omega)
  have n : above a Q+1=above a P := by
    have w : above a Q=above a (cut a c P i) := cPop (by omega) (by omega)
    rw [w];exact dPop (by omega) (by omega) v p
  have m : T a Q a+1=T a (cut a c P i) a := dPop (by omega) (by omega) (by omega) (survives q (by omega) (by omega))
  have h:Hall.L a c (cut a c P i)=r:=by
    unfold Hall.L;rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      popfull (r:=2*a+r) (fun z d u=>survives ((f.row _ d (by omega)).mpr u) (by omega) (by omega)),
      pop0 (l:=2*a+r) (fun z d u p=>by have := (f.row _ (by omega) u).mp p.1;omega)]
    omega
  rw [Hall.counts s (cut a c P i),h] at m
  have := f.count s
  apply both p q (by omega) (by omega) (by omega)
  apply simple (P:=Q) (r:=r) s tl (duoFrame f.toFrame (by omega) (by omega)) _
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.front 0 (by omega)))
    (by omega) (by omega)
  · intro j t;unfold Q;rw [duoEq,f.row _ (by omega) (by omega)];unfold D;omega
  intro z g;have := f.roof _ g.1.1;have w:=g.2;unfold D at w;omega

theorem Arc.middle (s:Size a c) (f:Arc a c r u P) (l:a+(c-2)≤i) (v:i≤a+k a c+r) :
    F a c (cut a c P i)=0:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  apply pop0;intro z b d p
  have :=f.far _ b d p.1;have :=p.2;unfold D at this;omega

theorem Arc.origin (s:Size a c) (f:Arc a c r u P) (o:r%2=1) :
    won a c (cut a c P (2*a)):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  have q:=f.full (a+2*(c-1)) (by omega) (by omega)
  have h:=(f.oddHigh s (Table.double s) o (by omega) (by omega) q
    (by rw [f.middle s (by omega) (by omega)])).2
  exact done h.1 h.2

theorem Arc.pen (s:Size a c) (f:Arc a c r u P) (o:r%2=1) :
    won a c (cut a c P (2*a-2)):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  let Q:=cut a c P (2*a-2)
  have n:=f.stage.balance _ (Nat.le_refl _) (.inl rfl)
  have ub:U a Q (c-3)%2=1:=by
    unfold U at *
    rw [popEq (Q:=trimF a c P) (fun z b d=>by
      rw [trimLo (by omega)]
      exact ⟨And.left,fun h=>survives h (by omega) (by omega)⟩)]
    omega
  have tc:T a Q (c-3)=r:=by
    unfold T;rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      popfull (r:=2*a+r) (fun z d u=>survives ((f.row _ d (by omega)).mpr u) (by omega) (by omega)),
      pop0 (l:=2*a+r) (fun z d u p=>by have := (f.row _ (by omega) (by omega)).mp p.1;omega)]
    omega
  have last:Q (2*a-1):=survives (f.full _ (by omega) (by omega)) (by omega) (by omega)
  have hi:H a c Q (c-3)=1:=popSingle (by omega) (by omega) last
    (by intro z b d p;have :=p.2;unfold D at this;omega)
  have g:= (lowLaw s Q (f.toFrame.keep (by omega)) (c-3) (by omega)).mpr
    ⟨by omega,by omega,.inr ⟨survives ((f.row _ (by omega) (by omega)).mpr (by omega))
      (by omega) (by omega),by omega,hi,last⟩⟩
  exact done g.1 g.2

end Flex
end
end NearPass.Index
