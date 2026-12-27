import NearLineMiddleProtectedSpineOne
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem tailThrough (s : Size a c) (tw : TwoRowsLaw a c)
    (u : Tail a c h r P) (ig : i<a) (g : P (a+i)) (l : i=2 ∨ r<i ∧ i≤k a c+r) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := u.limits s
  have eq : k a c=a+1-c := rfl
  have p := survives (a:=a) (c:=c) (x:=a+i) u.c0 (by omega) (by omega)
  let Q := duo a c P (a+i) (2*a)
  have f : Rows a c Q :=
    ⟨duoFrame u.toFrame (by omega) (by omega),fun _ p=>u.bound s _ p.1.1,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((u.row 0 (by omega)).mpr (by omega)),
      fun p=>p.2 (.inl rfl)⟩
  have e : above a Q%2=0 := by
    have := u.oddB s
    have := dPop (a:=a) (c:=c) (l:=a) (r:=2*a) (by omega) (by omega) (by omega) g
    unfold above at *;unfold Q duo;rw [cPop (by omega) (by omega)];omega
  have odd : T a (cut a c P (a+i)) a%2=1 := by
    rcases l with e'|⟨n,d⟩
    · subst i
      have v : T a (cut a c P (a+2)) a=3 := by
        unfold T;rw [Gap.add _ (j:=2*a+2) (by omega) (by omega),popfull (r:=2*a+2) (by
          intro z l v;rcases show z=2*a ∨ z=2*a+1 by omega with rfl|rfl
          · exact survives u.c0 (by omega) (by omega)
          exact survives u.c1 (by omega) (by omega))]
        have j : cut a c P (a+2) (2*a+k a c+r) := ⟨u.far,by unfold D;omega⟩
        rw [popSingle (by omega) (by omega) j (by
          intro z l r p;have := u.roof _ p.1;have := p.2;unfold D at this;omega)]
        omega
      rw [v]
    have b : T a (cut a c P (a+i)) a=T a P h := by
      unfold T;rw [Gap.add _ (j:=2*a+h) (by omega) (by omega),
        pop0 (l:=2*a+h) (by intro z l r p;have := u.roof _ p.1;have := p.2;unfold D at this;omega),
        Nat.add_zero,cPop (by omega) (by omega)]
    rw [b];exact u.oddNear s
  have w : T a Q a+1=T a (cut a c P (a+i)) a := dPop (by omega) (by omega) (by omega) p
  refine done p ((tw f).mpr (Two.oddMin e (by omega) (b:=1) ?_ rfl))
  refine ⟨⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.c1⟩,?_⟩
  intro j q;exact Nat.le_of_not_gt (fun e=>f.gap (by have := q.2; rwa [show j=0 by omega] at this))

theorem bReply (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (tw : TwoRowsLaw a c)
    (u : Tail a c h r P) (ig : i<a) (g : P (a+i)) : ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := u.limits s
  have eq : k a c=a+1-c := rfl
  by_cases lo : i=0
  · subst i;exact tailB0 s ll hl u
  by_cases through : i=2 ∨ r<i ∧ i≤k a c+r
  · exact tailThrough s tw u ig g through
  by_cases one : i=1
  · subst i
    by_cases d : h=c-3
    · have p := (u.row 2 (by omega)).mpr (by omega)
      exact fun L=>(recursion.mp L).2 ⟨_,(tailOne s ll hl u (by omega) p (by omega) (by omega)
        (by omega)).1⟩
    have p := (u.row (a-2) (by omega)).mpr (by omega)
    exact fun L=>(recursion.mp L).2 ⟨_,(tailOne s ll hl u (by omega) p (by omega) (by omega)
      (by omega)).1⟩
  exact fun L=>(recursion.mp L).2 ⟨_,(tailOne s ll hl u ig g (by omega) (by omega) (by omega)).2⟩

#print axioms bReply
end
end NearPass.SpineBand
