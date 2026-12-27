import NearLineMiddleProtectedHingeLow
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC Guarded

theorem Panel.lock (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (u : Panel a c l w t P) (p : P (a+i))
    (d : (w<i ∧ i<c-2 ∧ b=c-2) ∨ (i=a-2 ∧ b=c-3)) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.even
  have := u.lo;have := u.lt;have := u.hi;have := u.near;have := u.below;have := u.rem
  have km : k a c=a+1-c := rfl
  let Q := duo a c P (a+i) (a+2)
  have q := u.low 2 (by omega)
  have n : above a Q+2=above a P := duoCount p q (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  have low (z : Nat) (h : a≤z) (v : z<a+(c-2)) : Q z ↔ z≠a+i ∧ z≠a+2 := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (by
      rw [←Nat.add_sub_of_le h];exact u.low _ (by omega))]
  have hi (z : Nat) (h : a+k a c≤z) (v : z<2*a) : Q z ↔ z≠a+i := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (u.full _ h v)];omega
  refine done (survives q (by omega) (by omega)) (Anchor.anchor (x:=2) (r:=2) (t:=b) (P:=Q)
    s ll hl hh ⟨⟨duoFrame u.toFrame (by omega) (by omega),by omega,by omega,by omega,
    by omega,by omega,by omega,fun h=>((low _ (by omega) (by omega)).mp h).2 rfl,?_,?_⟩,
    by omega,by omega,by omega,(hi _ (by omega) (by omega)).mpr (by omega),?_,?_,?_⟩)
  · intro z h v e;rw [low _ (by omega) (by omega),low _ (by omega) (by omega)];omega
  · intro z v;unfold Q;rw [duoEq]
    by_cases r : z<3*a
    · rw [u.right _ v r];unfold D;omega
    exact iff_of_false (fun j=>by have := u.fourth _ (by omega) j.1;unfold D at j;omega) (by omega)
  · unfold U
    rcases d with ⟨_,_,rfl⟩ | ⟨rfl,rfl⟩
    · have j := popDrop (P:=fun z=>z≠a+i) (Q:=Q) (l:=a) (r:=a+(c-2)) (x:=a+2)
        (by omega) (by omega) (by omega) (fun _ h v=>low _ h v)
      have h : pop (fun z=>z≠a+i) a (a+(c-2))+1=a+(c-2)-a :=
        cutCount (x:=a+i) (by omega) (by omega) (fun _ _ _=>Iff.rfl)
      omega
    have h : pop Q a (a+(c-3))+1=a+(c-3)-a :=
      cutCount (x:=a+2) (by omega) (by omega) (by intro z h v;rw [low _ h (by omega)];omega)
    omega
  · unfold H
    rcases d with ⟨_,_,rfl⟩ | ⟨rfl,rfl⟩
    · rw [popfull (by intro z h v;exact (hi _ (by omega) v).mpr (by omega))];omega
    have h : pop Q (a+k a c+(c-3)) (2*a)+1=2*a-(a+k a c+(c-3)) :=
      cutCount (x:=a+(a-2)) (by omega) (by omega) (fun _ h v=>hi _ (by omega) v)
    omega
  unfold H
  rcases d with ⟨_,_,rfl⟩ | ⟨rfl,rfl⟩
  · rw [popfull (by intro z h v;exact (hi _ (by omega) v).mpr (by omega))];omega
  have h : pop Q (a+k a c+2) (2*a)+1=2*a-(a+k a c+2) :=
    cutCount (x:=a+(a-2)) (by omega) (by omega) (fun _ h v=>hi _ (by omega) v)
  omega

#print axioms Panel.lock
end
end NearPass.Hinge
