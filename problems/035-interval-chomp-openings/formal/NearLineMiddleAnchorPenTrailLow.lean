import NearLineMiddleAnchorPenTrailReturn
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Trail.hit (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Trail a c l t P)
    (d : 0<y) (v : y≤t) :
    won a c (cut a c P (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  let Q := cut a c P (a+y)
  change won a c Q
  have p := f.get s (z:=a+y) (by omega) (by omega)
  have g := clip s d (by omega) p
  have := g.b; have := f.eb s
  have counts := g.counts' s
  have frame : Frame a c Q := f.toFrame.keep (by omega)
  have p0 : Q a := survives (f.get s (by omega) (by omega)) (by omega) (by omega)
  have c0 : Q (2*a) := survives f.origin (by omega) (by omega)
  have roof : ∀ z, Q z → z<3*a := fun z p => f.roof s _ p.1
  have b : above a Q%2=0 := by unfold Q; omega
  have last : ¬Q (2*a-1) := fun q => f.last s q.1
  by_cases m : T a P y%2=1
  · apply retStop s tl ol frame roof p0 c0 last b (by unfold Q; omega)
    intro i _ p j q; have := ((g.left _).mp p).2;have := ((g.right _).mp q).2;omega
  have n : T a P y%2=0 := by omega
  obtain ⟨r,⟨h,u,w,_,m'⟩,_⟩ := f.split d v n
  by_cases o : V a c P y%2=1
  · by_cases e : y=2
    · subst y
      apply done c0
      have b' : above a (cut a c Q (2*a))=above a Q := cPop (by omega) (by omega)
      have n' : T a Q a%2=1 := by unfold Q;rw [Hall.counts s];omega
      have u' : T a (cut a c Q (2*a)) a+1=T a Q a := dPop (by omega) (by omega) (by omega) c0
      apply (tl ⟨frame.keep (by omega),fun z p => roof _ p.1,survives p0 (by omega) (by omega),
        fun p => p.2 (.inl rfl)⟩).mpr
      apply Two.oddMin (by omega) (by omega) (b:=1) _ rfl
      refine ⟨⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr u⟩,?_⟩
      intro i p;have := p.2.2;unfold D at this; omega
    exact clearToOdd s ol frame p0 c0 roof b last (by unfold Q;omega)
      (survives (f.get s (by omega) (by omega)) (by omega) (by omega))
      (survives (f.get s (by omega) (by omega)) (by omega) (by omega))
      (fun _ q => by have := ((g.right _).mp q).2;omega)
  have j : T a P (y-1)%2=1 := by
    unfold T at n ⊢
    rw [show 2*a+y=2*a+(y-1)+1 by omega,pop,ite_eq_left (show 2*a≤2*a+(y-1) by omega),bit1 u] at n
    omega
  have q := f.get s (z:=a+(y-1)) (by omega) (by omega)
  apply done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P (a+y) (a+(y-1)))
  rw [swapped]
  refine ret s ll hl tl ol (f.back s (w:=t) (b:=l) (by omega) (by omega) (by omega) (by omega)
    j (.inl ⟨rfl,.inr r⟩) (.inl ⟨rfl,by omega⟩) ?_)
  rw [swapped]
  have z : F a c (duo a c P (a+y) (a+(y-1)))=F a c Q := by
    apply fEq s
    intro i;apply and_congr_right;intro b
    exact ⟨And.left,fun p => ⟨p,by have := ((g.right i).mp ⟨b,p⟩).2;unfold D;omega⟩⟩
  rw [z]; unfold Q;omega

end
end NearPass.Anchor.Pen
