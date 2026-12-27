import NearLineMiddleSwitchShort
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine

theorem Third.wide (s : Size a c) (wl : WideLaw a c) (f : Third a c h y r P)
    (full : ∀ i,c-3≤i → i<a → P (a+i)) (v : r=h) (l : y<t) (g : t<c-3)
    (o : Hall.F a c (cut a c P (a+(k a c+t)))%2=1) :
    won a c (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  let z:=a+(k a c+t)
  have ez : z=a+(k a c+t):=rfl
  have q := f.high.high (z:=2*a-1) s (by omega) (by omega)
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P z (2*a-1))
  apply wl (h:=h) (y:=y) (t:=t)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.odd,f.span,f.even,l,by omega,
    fun i w=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ (by omega)),fun p=>f.first p.1.1,
    f.mid.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega))),
    ⟨(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre.2⟩,
    fun p => f.second p.1.1,
    f.endB.byEq (by omega) (fun z j w => (duoSame (by omega) (by omega) (by omega) (by omega))),
?_,?_,?_,?_⟩
  · intro x b d
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤x by omega)
    rw [duoBefore (by omega) (by omega),and_iff_right (full _ (by omega) (by omega))]
    omega
  · intro x b d
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
    rw [duoEq,f.lowC _ (by omega)];unfold D;omega
  · intro x b p
    have := f.roof x p.1.1
    have n := p.2;have m :=p.1.2
    unfold D at n m
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
    have :=f.highC _ (by omega) p.1.1 y (by omega) f.second
    omega
  unfold Anchor.far; rw [popEq (Q:=cut a c P z) (by
    intro x b d
    exact ⟨fun p=>p.1,fun p=>⟨p,by have :=p.2; unfold D at this ⊢; omega⟩⟩)]
  exact o

theorem Third.highMove (s : Size a c) (tl : TwoRowsLaw a c) (pl : ProtectedLaw a c)
    (wl : WideLaw a c) (f : Third a c h y r P) (l : c-2≤i) (v : i≤a-3) (p : P (a+i)) :
    Hall.Answer a c (Forms a c) (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have := f.odd;have := f.span;have := f.even;have := f.top
  have := f.pos;have := f.before;have := f.parity
  by_cases o : T a (cut a c P (a+i)) a%2=1
  · have d :=f.zeroAfter s tl p l (by omega) o
    exact .inl (Hall.done d.1 d.2)
  obtain ⟨b,e,n⟩:=f.rem s l v o
  rcases e with d|⟨t,j,w,d⟩
  · subst i
    exact .inr ⟨_,survives (b (c-1) (by omega) (by omega)) (by omega) (by omega),
      .inr (.inr ⟨_,_,_,f.center s b⟩)⟩
  subst i;apply Or.inl
  by_cases u : r<h
  · exact f.short s pl b u j w
  exact f.wide s wl b (by omega) j w n

#print axioms Third.highMove
end
end NearPass.Switch
