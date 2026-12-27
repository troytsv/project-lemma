import NearLineMiddleSwitchAfter
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Third.rem (s : Size a c) (f : Third a c h y r P)
    (l : c-2≤i) (v : i≤a-3) (o : T a (cut a c P (a+i)) a%2≠1) :
    (∀ i,c-3≤i → i<a → P (a+i)) ∧
    (i=c-2 ∨ ∃ t,y<t ∧ t<c-3 ∧ i=k a c+t) ∧
    Hall.F a c (cut a c P (a+i))%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  have near : L a c (cut a c P (a+i))=r := by
    unfold L
    rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      popfull (r:=2*a+r) (by
        intro z j w
        obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le j
        exact survives ((f.lowC _ (by omega)).mpr (by omega)) (by omega) (by omega)),
      pop0 (l:=2*a+r) (by
        intro z j w p
        obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
        have :=(f.lowC _ (by omega)).mp p.1;omega)]
    omega
  rw [counts s,near] at o
  have n : Hall.F a c (cut a c P (a+i))%2=1 := by omega
  obtain ⟨z,b,d,p⟩:=popPoint (show Hall.F a c (cut a c P (a+i))≠0 by omega)
  refine ⟨f.full _ b d p.1,?_,n⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le b
  have := f.highC j (by omega) p.1 y (by omega) f.second
  have := p.2;unfold D at this
  by_cases e : i=c-2
  · exact .inl e
  exact .inr ⟨i-k a c,by omega,by omega,by omega⟩

theorem Third.center (s : Size a c) (f : Third a c h y r P)
    (full : ∀ i,c-3≤i → i<a → P (a+i)) :
    Third a c h y r (duo a c P (a+(c-2)) (a+(c-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  let Q:=duo a c P (a+(c-2)) (a+(c-1))
  have d : ∀ z,2*a+k a c≤z → Q z → 3*a≤z := by
    intro z j p;have := p.2;unfold D at this;omega
  have g : Anchor.far a c Q=0 :=pop0 (by intro z j w p;have :=d _ j p;omega)
  have q : Packet a c r Q := by
    refine ⟨duoFrame f.toFrame (by omega) (by omega),.inr ⟨c-2,c-1,by omega,by omega,by omega,?_⟩,
      fun j w=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ w),?_,?_,
      by rw [g],fun z p=>f.roof _ p.1.1,fun z j p=>by have :=d _ (by omega) p;omega⟩
    · intro i j w
      unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (full _ j w)]
      omega
    · intro i j
      unfold Q;rw [duoEq,f.lowC _ j];unfold D;omega
    intro i j p;have :=d _ (by omega) p;omega
  refine ⟨q,f.low,f.odd,f.span,f.even,f.top,f.pos,f.before,f.parity,
    ?_,    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.guardB.2⟩,fun p=>f.gap p.1.1,fun p=>f.first p.1.1,
    f.mid.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega))),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    fun p => f.second p.1.1,
    f.endB.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega))),
    .inr g,fun p=>f.d0 p.1.1,?_,?_⟩
  · rcases f.before with z|z
    · intro z j v; omega
    exact f.start.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega)))
  · apply f.line.byEq (by omega)
    intro z l r;rw [duoEq];apply and_iff_left;unfold D;omega
  intro b;refine ⟨?_,fun p=>(f.tag b).2 p.1.1⟩
  rw [duoEq];exact ⟨(f.tag b).1,by unfold D;omega⟩

#print axioms Third.center
end
end NearPass.Switch
