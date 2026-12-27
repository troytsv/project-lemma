import NearLineMiddleProtectedHolesPenult
namespace NearPass.Band.Holes
open Interval NearRim Hall
noncomputable section
variable {a c i j t b l m r x y z d w v h : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem setup (s : Size a c) (u : Shape a c d P)
    (l : 1≤i) (r : i≤2) (p : P (a+i)) :
    let Q := duo a c P (2*a-1) (a+i)
    AtZero a c Q ∧ above a Q%2=1 ∧ F a c Q=pop P (2*a+k a c+i) (3*a-1) := by
  have := s.width;have := s.offset;have := s.odd
  have eq : k a c=a+1-c := rfl
  let Q := duo a c P (2*a-1) (a+i)
  have last := u.high (2*a-1) (by omega) (by omega)
  have same : ∀ z, 2*a+k a c≤z → z<3*a →
      (Q z ↔ P z ∧ 2*a+k a c+i≤z ∧ z<3*a-1) := by
    intro z l h;unfold Q;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.b0,
    fun h=>h.1.2 (.inl rfl),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.c0,
    fun _ q=>u.bound _ q.1.1,?_⟩,?_,?_⟩
  · intro z q t;have h := q.2;unfold D at h
    by_cases v : z=2*a+1
    · exact False.elim (u.c1 (v ▸ q.1.1))
    omega
  · have := duoCount (a:=a) (l:=a) (r:=2*a) last p
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    have h := u.oddB s;unfold above at *;omega
  change pop Q (2*a+k a c) (3*a)=_
  rw [Gap.add _ (j:=2*a+k a c+i) (by omega) (by omega),pop0 (r:=2*a+k a c+i) (by
    intro z l h p;have := ((same z l (by omega)).mp p).2;omega),Nat.zero_add,
    Gap.add _ (j:=3*a-1) (by omega) (by omega),pop0 (l:=3*a-1) (by
    intro z l h p;have := ((same z (by omega) h).mp p).2;omega),Nat.add_zero]
  exact popEq (by intro z l h;rw [same _ (by omega) (by omega)];exact and_iff_left ⟨l,h⟩)

theorem noSignal (s : Size a c) (u : Shape a c d P) :
    ¬Origin.Signal a c (duo a c P (2*a-1) (a+1)) := by
  have := s.width; have := s.offset;have := s.even
  rintro ⟨b,x,h,v,⟨l,p,m⟩,o,_⟩
  have nb : b≠1 := fun e=>p.2 (.inl (by omega))
  have w : P (a+(b-1)) := by
    rw [u.low _ (by omega) (by omega) (by omega),show a+(b-1)+1=a+b by omega]
    exact p.1.1
  exact m (b-1) (by omega) (by omega)
    ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr w)

theorem signal (s : Size a c) (u : Shape a c d P) (p : P (a+2)) :
    Origin.Signal a c (duo a c P (2*a-1) (a+2)) := by
  have := s.width; have := s.offset;have := s.even
  have eq : k a c=a+1-c := rfl
  refine ⟨1,3,by omega,by omega,⟨by decide,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr
    u.b1,fun _ l h=>by omega⟩,rfl,?_,?_⟩
  · have v := dPop (a:=a) (c:=c) (l:=a) (r:=a+3) (by omega) (by omega) (by omega)
      (survives (a:=a) (c:=c) (x:=2*a-1) p (by omega) (by omega))
    rw [cPop (x:=2*a-1) (by omega) (by omega),popfull (P:=P) (by
      intro z l h;rcases show z=a ∨ z=a+1 ∨ z=a+2 by omega with rfl|rfl|rfl
      · exact u.b0
      · exact u.b1
      exact p)] at v
    unfold U duo;omega
  unfold H duo
  rw [cPop (by omega) (by omega)]
  have v := dPop (a:=a) (c:=c) (l:=a+k a c+3) (r:=2*a) (by omega) (by omega) (by omega)
    (u.high (2*a-1) (by omega) (by omega))
  rw [popfull (P:=P) (fun _ _ _=>u.high _ (by omega) (by omega))] at v
  omega

#print axioms setup
#print axioms signal
end
end NearPass.Band.Holes
