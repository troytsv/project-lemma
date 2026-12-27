import TinyEightLowTerminal
import TinyEightLowStep
namespace Interval.Eight.Rock
open Cube
noncomputable section
variable {a g i j k l m n r x y z b d : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

namespace State
variable (s:State a i P z)
include s

theorem empty (hg:g=3 ∨ g=4) (h:z<2^(i+6)) :
    Loss a 8 (Regular.mark a g) P ↔ (base g i).testBit z := by
  have lo:=s.lo;have :=s.limit
  have cap : Roof a P:=by
    intro x p
    by_cases l:x<a+6
    · exact l
    have :=s.cap x p
    have u:=(s.vacant (Nat.le_refl _) (by omega)).mp (by rwa [Nat.add_comm])
    exact False.elim (u x (by
      by_cases w:2*a-7+i≤x
      · exact w
      exact False.elim (s.gap _ (by omega) (by omega) p)) p)
  rw [terminal lo hg s.view cap (by have :=s.many;omega) s.parity,head,Nat.mod_eq_of_lt h,(read hg s.limit h).1]

theorem jumpZero (hg:g=3 ∨ g=4) (l:i<j) (u:j≤6) (b:z<2^(6+j)) :
    (jump g i j).testBit z ↔ goodAt a 8 (Regular.mark a g) P j := by
  have lo:=s.lo
  have p:=s.middle j l (by omega)
  have cap:Roof a (cut a 8 P j):=by
    intro x q
    by_cases t:x<a+6
    · exact t
    have :=s.cap x q.1;have :=q.2;unfold D at this
    exact False.elim ((s.vacant (Nat.le_of_lt l) u).mp b x (by omega) q.1)
  rw [jump,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,sky_ok b,sky_ok s.small,
    Bool.xor_self,Bool.false_and,Bool.or_false,Bool.true_and,plug_at s.limit s.small]
  by_cases k:j=6
  · rw [ite_eq_left k,s.center hg (by omega) (by omega) p cap,show 1-d0 i=1 by unfold d0;split <;> omega]
    exact Iff.rfl
  have v:View a (cut a 8 P j) (head i z-2^j):=by
    have t:=(s.view.read j (by omega)).mpr (by rw [cell,ite_eq_left (by omega)];exact p)
    refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) s.view.small,?_⟩
    intro x r
    rw [erase t,s.view.read x r,cut]
    apply and_congr_right
    intro q
    by_cases e:x<6
    · rw [cell,ite_eq_left e];unfold D;omega
    by_cases w:x<13
    · unfold cell D;split <;> omega
    have :=show cell a x<a+i by
      by_cases h:cell a x<a+i
      · exact h
      exact False.elim (s.gap _ (by omega) (by unfold cell;split <;> omega) q)
    have h : a-7≤cell a x:=by unfold cell;split <;> omega
    unfold D;omega
  have d : pop (cut a 8 P j) 6 (a-7)%2=0:=by
    rw [Rim.cPop (by omega) (by omega),s.parity,d0,ite_eq_right (by omega)]
  rw [show pos i (z%2^(i+6))=head i z from rfl,ite_eq_right k,lift_ok (by omega) s.view.small,Bool.and_eq_true,
    s.view.read j (by omega),cell,ite_eq_left (by omega),goodAt,terminal lo hg v cap
      (s.plenty (by omega)) d]

theorem jumpLive (l:i<j) (u:j≤6) (b:2^(6+j)≤z) :
    (jump g i j).testBit z ↔ (answer g j).testBit (update i z j) := by
  have t:=wipes (wipe (answer g j) (6+i) (j-i)) s.small (b:=i) (k:=1) (by omega)
  have v:=wipes (answer g j) t.2.1 (b:=6+i) (k:=j-i) (by omega)
  rw [jump,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,sky_ok s.small,
    sky_at,decide_eq_false (by omega:¬z<2^(6+j)),t.1,v.1]
  simp [update]

end State
#print axioms State.jumpZero
#print axioms State.jumpLive

end
end Interval.Eight.Rock
