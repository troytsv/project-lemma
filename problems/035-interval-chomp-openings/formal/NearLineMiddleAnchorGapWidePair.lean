import NearLineMiddleAnchorGapWideBase
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Cool.keepPair (s : Size a c) (f : Cool a c y P) (p : P i) (q : P (i+1))
    (range : (a+2≤i ∧ i+1<a+(y-2) ∧ i%2=(a+2)%2) ∨
             (a+(y+1)≤i ∧ i+1<a+(c-3) ∧ i%2=(a+(y+1))%2)) :
    Cool a c y (duo a c P i (i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.top,f.even,?_,?_,
    fun p=>f.last p.1.1,?_,?_,?_,?_,fun p=>f.none p.1.1,?_,?_,?_,?_,?_,?_,fun z p=>f.roof z p.1.1⟩
  · have n := duoCount (l:=a) (r:=2*a) (a:=a) p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    unfold above at *;omega
  · unfold H;rw [popEq (Q:=P) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))];exact f.high
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b0
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.b1
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guard
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.stop
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.edge
  · rcases range with d|d
    · exact f.left.drop (i:=i) (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) d.2.2
    exact f.left.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
  · rcases range with d|d
    · exact f.right.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))
    exact f.right.drop (i:=i) (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) d.2.2
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0
  · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c1
  rcases range with d|d
  · apply f.cp.restrict (i:=i+a) (by omega) _ (by omega)
    intro z l r
    rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  exact f.cp.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega))

theorem Cool.start (s : Size a c) (ol : OriginLaw a c) (f : Cool a c y P) :
    pair a c P a (a+1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.top;have := f.even;have := f.eb;have := f.high
  apply both f.b0 f.b1 (by omega) (by omega) (by omega)
  let Q := duo a c P a (a+1)
  have am : ∀ z,Q z → z<2*a := by
    intro z p;have := f.roof z p.1.1; have t:=p.1.2;unfold D at t;omega
  obtain ⟨b,m,e⟩:=pairStart s (i:=y-2) (P:=Q) (by omega) (by omega) (by omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guard)
    (f.left.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)))
    (fun p=>p.1.2 (.inl rfl)) (fun p=>p.2 (.inl rfl))
  refine ol.far (duoFrame f.toFrame (by omega) (by omega)) (fun z p=>by have := am z p;omega)
    (fun z p _=>by have := am z p;omega) ?_ ?_ m e
  · have n := duoCount (l:=a) (r:=2*a) (a:=a) f.b0 f.b1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    unfold above at *;omega
  unfold F;rw [pop0 (fun z l _ p=>by have := am z p;omega)]
end
end NearPass.Anchor.Gap
