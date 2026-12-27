import NearLineMiddleAnchorGapDart
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Branch.edgeLoss (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Branch a c h P)
    (p : P (a+(c-3))) : won a c (cut a c P (a+(c-3))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  apply done (survives f.c2 (by omega) (by omega))
  let Q := duo a c P (a+(c-3)) (2*a+2)
  change Loss a c off Q
  have e : above a Q+1=above a P := popDrop (by omega) (by omega) p
    (fun z j u => (duoBefore (by omega) (by omega)).trans
      (and_congr_right (fun _ => and_iff_left (by omega))))
  have u : U a Q (c-2)=U a P (c-3) := by
    unfold U Q duo;rw [cPop (by omega) (.inr (by omega)),show a+(c-2)=a+(c-3)+1 by omega,pop,
      ite_eq_left (show a≤a+(c-3) by omega),bit0 (fun q=>q.2 (.inl rfl)),Nat.add_zero,
      cPop (by omega) (.inr (by omega))]
  have w : T a Q a+1=T a P a := popDrop (by omega) (by omega) f.c2 (by
    intro z j u;unfold Q;rw [duoEq];apply and_congr_right;intro q
    have := f.roof _ q;unfold D;omega)
  have := f.shortB s
  apply gapGood s ll hl hh (r:=1)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),fun z p => by have := f.roof _ p.1.1; omega,
    by omega,by omega,?_,fun p => f.c1 p.1.1⟩,rfl,by omega,by omega,by omega,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.last,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.prev,
    fun p => p.1.2 (.inl rfl),?_⟩
  · intro i v;rw [show 2*a+i=2*a by omega]
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.c0
  intro i b j p n
  by_cases t : 1<i
  · exact False.elim (n 1 (by omega) t ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.b1 s)))
  omega

theorem Branch.swipe (s : Size a c) (f : Branch a c h P) (hi : h=c-4)
    (d : a+k a c+2≤i) (u : i<2*a-3) (p : P i) (t : Dart a c 2 P) :
    Answer a c (fun Q=>Branch a c h Q ∧ Dart a c 2 Q) (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.high;have := f.eb;have := f.ec
  have m : pop P (a+k a c+2) (2*a-3)%2=0 := by
    have t := f.regular hi
    unfold H at t
    rw [Gap.add _ (j:=2*a-3) (by omega) (by omega),Gap.add _ (l:=2*a-3) (j:=2*a-2) (by omega)
       (by omega),popSingle (l:=2*a-3) (r:=2*a-2) (by omega) (by omega) f.prev (by intros;omega),
       popSingle (l:=2*a-2) (r:=2*a) (by omega) (by omega) f.last (by intro z l r q;have m : z≠2*a-2 := fun e=>f.pen (e ▸ q);omega)] at t
    omega
  obtain ⟨j,v,b,q,g⟩:=popOther d u p m
  let Q := duo a c P i j
  have eq : ∀ z,2*a≤z → z<2*a+k a c → (Q z ↔ P z) := fun z l v=>
    duoSame (by omega) (by omega) (by omega) (by omega)
  have ec : T a Q a=T a P a := by
    unfold T;apply popEq;intro z b m
    exact ⟨fun p=>p.1.1,fun p=>(eq z b (by have := f.roof _ p;omega)).mpr p⟩
  have eb : above a Q+2=above a P := duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have cnt : H a c Q 2+2=H a c P 2 := duoCount p q (by omega) d (by omega) v (by omega) (by omega) c
  have := f.regular hi
  refine .inr ⟨j,survives q (by omega) (by omega),?_,t.copy eq⟩
  change Branch a c h Q
  exact ⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.high,
    fun i v=>(duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.edge _ v),
    by omega,(eq _ (by omega) (by omega)).mpr f.c0,fun p=>f.c1 p.1.1,
    (eq _ (by omega) (by omega)).mpr f.c2,by omega,fun _ p=>f.roof _ p.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.last,
    fun p=>f.pen p.1.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.prev,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.spare,
    fun _=>by omega,fun _=>by omega,fun _=>by omega⟩

end
end NearPass.Anchor.Gap
