import NearLineMiddleProtectedHingeHigh
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor.Pen Two

structure Prev (a c l t : Nat) (P : Board) extends Dusk a c l t P where
  lt : l<c-3
  full : ∀ z, a+k a c≤z → z<2*a → (P z ↔ z≠2*a-2)

theorem Prev.hits (s : Size a c) (u : Prev a c l t P)
    (p : P (a+i)) (h : 2≤i) (r : i<a-2) :
    Anchor.Core a c 2 2 (if i<c-3 then c-2 else c-3)
      (duo a c P (a+i) (a+(if i=2 then 3 else 2))) := by
  have := s.width;have := s.offset;have := s.even
  have := u.low;have := u.top;have := u.start
  have ke : k a c=a+1-c := rfl
  let x := if i=2 then 3 else 2
  let b := if i<c-3 then c-2 else c-3
  let Q := duo a c P (a+i) (a+x)
  have g : (i=2 ∧ x=3) ∨ (2<i ∧ x=2) := by unfold x;split <;> omega
  have v : (i<c-3 ∧ b=c-2) ∨ (c-3≤i ∧ b=c-3) := by unfold b;split <;> omega
  have n : above a Q+2=above a P := duoCount p (u.row x (by omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  have low (z : Nat) (h : a≤z) (v : z<a+(c-2)) : Q z ↔ z≠a+i ∧ z≠a+x := by
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (by
      rw [←Nat.add_sub_of_le h];exact u.row _ (by omega))]
  have hi (z : Nat) (h : a+k a c≤z) (v : z<2*a) : Q z ↔ z≠2*a-2 ∧ z≠a+i := by
    unfold Q;rw [duoBefore (by omega) (by omega),u.full _ h v];omega
  change Anchor.Core a c 2 2 b Q
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),by omega,by omega,by omega,
    by omega,by omega,by omega,?_,?_,?_⟩,
    by omega,by omega,by omega,(hi _ (by omega) (by omega)).mpr (by omega),?_,?_,?_⟩
  · rw [low _ (by omega) (by omega)];omega
  · intro z h v e;rw [low _ (by omega) (by omega),low _ (by omega) (by omega)];omega
  · intro z v;unfold Q;rw [duoEq,u.right _ v];unfold D;omega
  · unfold U
    by_cases d : i<c-3
    · have j := popDrop (P:=fun z=>z≠a+i) (Q:=Q) (l:=a) (r:=a+b) (x:=a+x)
        (by omega) (by omega) (by omega) (fun _ h v=>low _ h (by omega))
      have h : pop (fun z=>z≠a+i) a (a+b)+1=a+b-a :=
        cutCount (x:=a+i) (by omega) (by omega) (fun _ _ _=>Iff.rfl)
      omega
    have j : pop Q a (a+b)+1=a+b-a :=
      cutCount (x:=a+x) (by omega) (by omega) (by intro z h v;rw [low _ h (by omega)];omega)
    omega
  · unfold H
    by_cases d : i<c-3
    · rw [popfull (by intro z h v;exact (hi _ (by omega) v).mpr (by omega))];omega
    have j : pop Q (a+k a c+b) (2*a)+1=2*a-(a+k a c+b) :=
      cutCount (x:=2*a-2) (by omega) (by omega) (by intro z h r;rw [hi _ (by omega) r];omega)
    omega
  unfold H
  have j : 2*a-2≠a+i := by omega
  by_cases d : a+k a c+2≤a+i
  · have n := popDrop (P:=fun z=>z≠2*a-2) (Q:=Q) (l:=a+k a c+2) (r:=2*a) (x:=a+i)
      d (by omega) (by omega) (fun _ h v=>hi _ (by omega) v)
    have j : pop (fun z=>z≠2*a-2) (a+k a c+2) (2*a)+1=2*a-(a+k a c+2) :=
      cutCount (x:=2*a-2) (by omega) (by omega) (fun _ _ _=>Iff.rfl)
    omega
  have n : pop Q (a+k a c+2) (2*a)+1=2*a-(a+k a c+2) :=
    cutCount (x:=2*a-2) (by omega) (by omega) (by intro z h r;rw [hi _ (by omega) r];omega)
  omega

#print axioms Prev.hits
end
end NearPass.Hinge
