import NearLineMiddleProtectedSpineFirst
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem tailZero (s : Size a c) (tw : TwoRowsLaw a c) (u : Tail a c h r P) :
    pair a c P (2*a) (2*a+1) := by
  have := s.width;have := s.offset;have := u.limits s
  have eq : k a c=a+1-c := rfl
  refine both u.c0 u.c1 (by omega) (by omega) (by omega) ?_
  let Q := duo a c P (2*a) (2*a+1)
  have high := u.bound s
  have g : Rows a c Q :=
    ⟨duoFrame u.toFrame (by omega) (by omega),fun _ p=>high _ p.1.1,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr
        ((u.row 0 (by omega)).mpr (by omega)),fun p=>p.1.2 (.inl rfl)⟩
  have ne : ∀ i, Two.Left a c Q i → 2≤i ∧ i<h := by
    intro i p;have := p.1;have := u.roof _ p.2.1.1;have t := p.2.1.2;have j := p.2.2
    unfold D at t j;omega
  have far : ∀ i, Two.Right a c Q i → i=r := by
    intro i p;have := u.roof _ p.2.1.1;omega
  have q : Two.Right a c Q r := ⟨by omega,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.far⟩
  have l : L a c Q%2=1 := by
    have m := duoCount (a:=a) (l:=2*a) (r:=2*a+h) u.c0 u.c1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    have j := u.oddNear s
    rw [←Two.tAll (t:=h) (by omega) (fun _ p=>(ne _ p).2)]
    unfold T at *;unfold Q;omega
  have b : above a Q%2=1 := by
    unfold above; rw [popEq (Q:=P) (by intro z t d;exact duoSame (by omega) (by omega) (by omega) (by omega))]
    exact u.oddB s
  obtain ⟨i,m⟩:=Two.leftMin (show L a c Q≠0 by omega)
  have w := ne i m.mem
  have e : i%2=0 := by
    by_cases e : i%2=0
    · exact e
    have z : P (2*a+(i-1)) := by
      rw [u.aligned _ (by omega) (by omega) (by omega),show 2*a+(i-1)+1=2*a+i by omega]
      exact m.mem.2.1.1
    have := m.least (i-1) ⟨by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr z⟩
    omega
  exact (tw g).mpr (Two.splitValid s m (by omega) l (by rw [q.only s far])
    (.inl ⟨h,fun _ p=>(ne _ p).2,fun _ p=>by have := far _ p;omega⟩))

#print axioms tailZero
end
end NearPass.SpineBand
