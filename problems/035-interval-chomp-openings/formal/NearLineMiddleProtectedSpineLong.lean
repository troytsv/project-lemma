import NearLineMiddleProtectedSpineExtra
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

namespace Long

theorem basic (s : Size a c) (u : Long a c P) (l : a≤z) (v : z<2*a+(c-3)) : P z := by
  have := s.width;have := s.offset
  by_cases d : z<2*a
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact u.prefixB _ (by omega)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤z);exact u.prefixC _ (by omega)

theorem topB (s : Size a c) (u : Long a c P) : above a P=a := by
  have := s.offset
  unfold above;rw [popfull (fun z l v=>u.basic s l (by omega))];omega

theorem free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Long a c P) : AFree a c P := by
  have := s.width;have := s.offset;have := s.even
  apply LowC.lowQuiet s ll hl u.toFrame (u.prefixB 0 (by omega))
    (fun _=>u.basic s (by omega) (by omega))
  unfold U
  rw [popfull (fun _ l v=>u.basic s l (by omega))];omega

theorem nearCount (s : Size a c) (u : Long a c P) : T a P (c-2)=c-3 := by
  have := s.width;have := s.offset
  unfold T;rw [show 2*a+(c-2)=2*a+(c-3)+1 by omega,pop,ite_eq_left (by omega),bit0 u.gap,
    popfull (fun _ l v=>u.basic s (by omega) v)];omega

theorem middle (s : Size a c) (u : Long a c P) :
    pop P (2*a+(c-3)) (3*a-2)%2=0 := by
  have := s.width;have := s.offset;have := s.even
  have := u.even;have := u.aligned.even (by omega)
  rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
    pop0 (r:=2*a+(c-2)) (by intro z l d p;exact u.gap ((show z=2*a+(c-3) by omega) ▸ p)),
    Gap.add _ (j:=2*a+2*(c-1)) (by omega) (by omega),
    Gap.add _ (l:=2*a+2*(c-1)) (j:=3*a-3) (by omega) (by omega),
    pop0 (l:=3*a-3) (by intro z l d p;exact u.noJ ((show z=3*a-3 by omega) ▸ p))]
  omega

theorem safeB (s : Size a c) (tw : TwoRowsLaw a c) (u : Long a c P)
    (l : 2≤i) (v : i<a) (o : T a (cut a c P (a+i)) a%2=1) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.odd
  let Q := duo a c P (a+i) (2*a)
  have p := survives (a:=a) (c:=c) (x:=a+i) (u.prefixC 0 (by omega)) (by omega) (by omega)
  have f : Rows a c Q := by
    refine ⟨duoFrame u.toFrame (by omega) (by omega),?_,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.prefixB 0 (by omega)),
      fun h=>h.2 (.inl rfl)⟩
    intro z q;have := u.roof z q.1.1;have := q.2;unfold D at this;omega
  have e : above a Q%2=0 := by
    have := u.topB s
    have := dPop (a:=a) (c:=c) (l:=a) (r:=2*a) (by omega) (by omega) (by omega) (u.prefixB i v)
    unfold above at *;unfold Q duo;rw [cPop (by omega) (by omega)];omega
  have w : T a Q a+1=T a (cut a c P (a+i)) a := dPop (by omega) (by omega) (by omega) p
  refine done p ((tw f).mpr (Two.oddMin e (by omega) (b:=1) ?_ rfl))
  refine ⟨⟨by unfold k;omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    (u.prefixC _ (by omega))⟩,?_⟩
  intro j q;exact Nat.le_of_not_gt (fun e=>f.gap (by have := q.2; rwa [show j=0 by omega] at this))

theorem small (s : Size a c) (ll : LowLaw a c) (u : Long a c P)
    (v : i<c-2) (o : i=0 ∨ i%2=1) : ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.even
  let Q := cut a c P (a+i)
  have f : Frame a c Q := u.toFrame.keep (by omega)
  intro loss;apply (recursion.mp loss).2
  by_cases d : i=0
  · subst i
    have g : U a Q 2=1 := popSingle (x:=a+1) (by omega) (by omega)
      (survives (u.prefixB _ (by omega)) (by omega) (by omega)) (by
        intro z l v p;have := p.2;unfold D at this;omega)
    have h : H a c Q 2=c-3 := by
      unfold H Q;rw [cPop (by omega) (by unfold k;omega),
        popfull (fun _ l v=>u.basic s (by omega) (by omega))];unfold k;omega
    exact ⟨2,(ll _ f _ (by omega)).mpr ⟨by omega,by omega,.inl
      ⟨pop0 (by intro z l h p;have := p.2;unfold D at this;omega),1,by omega,
        ⟨survives (u.prefixB _ (by omega)) (by omega) (by omega),
        fun _ t p=>p.2 (.inl (by omega))⟩,rfl⟩⟩⟩
  refine ⟨c-2,Guarded.winP s ll f
    (survives (u.basic s (by omega) (by omega)) (by omega) (by omega)) ?_ ?_
    (survives (u.prefixC 0 (by omega)) (by omega) (by omega))⟩
  · have g := dPop (a:=a) (c:=c) (l:=a) (r:=a+(c-2)) (by omega) (by omega)
      (by omega) (u.prefixB i (by omega))
    rw [popfull (P:=P) (fun _ l v=>u.basic s l (by omega))] at g;unfold U;omega
  unfold T; rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
    pop0 (l:=2*a+i) (by intro z l h p;have := p.2;unfold D at this;omega),
    popfull (by intro z l h;exact survives (u.basic s (by omega) (by omega)) (by omega) (by omega))]
  omega
end Long

#print axioms Long.small
#print axioms Long.safeB
end
end NearPass.SpineBand
