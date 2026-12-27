import NearLineMiddleSwitchRailHigh
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing

theorem Rise.wide (s : Size a c) (wl : ArchLaw a c) (f : Rise a c h y r P)
    (v : r=h) (l : y<t) (g : t<c-3)
    (o : Hall.F a c (cut a c P (a+(k a c+t)))%2=1) :
    won a c (cut a c P (a+(k a c+t))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  let z:=a+(k a c+t)
  have ez : z=a+(k a c+t):=rfl
  have q := f.stock.high (z:=2*a-1) s (by omega) (by omega)
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P z (2*a-1))
  apply wl (h:=h) (y:=y) (t:=t)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.odd,f.span,f.oddB,l,g,
    fun i w=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ (by omega)),fun p=>f.gap p.1.1,
    f.mid.byEq (by omega) (fun z j w=>(duoSame (by omega) (by omega) (by omega) (by omega))),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.pre,fun p=>f.second p.1.1,
    fun i u w=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.endB i u w),?_,?_,?_,?_⟩
  · intro x b d
    have x0 : P x := by
      by_cases w : x=a+(c-3)
      · subst x;exact f.endB _ (by omega) (by omega)
      exact f.stock x (by omega) d
    rw [duoBefore (by omega) (by omega),and_iff_right x0]
    omega
  · intro x b d
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b
    rw [duoEq,f.lowC _ (by omega)];unfold D;omega
  · intro x b p
    have := f.roof x p.1.1
    have n := p.2;have m :=p.1.2
    unfold D at n m
    have := f.highC _ b (by omega) p.1.1;omega
  unfold Anchor.far; rw [popEq (Q:=cut a c P z) (by
    intro x b d
    exact ⟨fun p=>p.1,fun p=>⟨p,by have :=p.2; unfold D at this ⊢; omega⟩⟩)]
  exact o

theorem Rise.highMove (s : Size a c) (wl : ArchLaw a c) (f : Rise a c h y r P)
    (l : c-2≤i) (v : i<a) (p : P (a+i)) : won a c (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.low;have :=f.odd;have :=f.span;have :=f.top;have :=f.oddB
  have :=f.pos;have :=f.before;have :=f.parity
  by_cases o : T a (cut a c P (a+i)) a%2=1
  · have d :=f.zeroAfter s (Table.double s) p l v o
    exact Hall.done d.1 d.2
  obtain ⟨⟨t,j,w,d⟩,n⟩:=f.rem s l v o
  subst i
  by_cases u : r<h
  · exact f.short s (Table.prot s) u j w
  exact f.wide s wl (by omega) j w n

#print axioms Rise.highMove
end
end NearPass.Switch.Rails
