import TinyEightLowView
namespace Interval.Eight.Rock
open Cube
noncomputable section
variable {a g i j k l m n r x y z b d : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000


theorem terminal (lo:31≤a) (hg:g=3 ∨ g=4) (v:View a P m)
    (cap:Roof a P) (many:3≤pop P 6 (a-16)) (eq:pop P 6 (a-7)%2=d) :
    Loss a 8 (Regular.mark a g) P ↔ (endMask g d).testBit m := by
  rcases hg with rfl|rfl
  · rw [Regular.mark,ite_eq_left rfl,Cube.Head.terminal lo cap v]
    rw [Rim.popAdd P (j:=a-15) (by omega) (by omega)] at eq
    have :=monoPop (l:=6) P (by omega:a-16≤a-15)
    unfold Cube.Head.accepts Cube.Head.ledger west east endMask
    rw [ite_eq_right (by omega),ite_eq_right (by omega),eq,ite_eq_left rfl]
  rw [Regular.mark,ite_eq_right (by decide),Cube.Next.terminal lo cap v]
  rw [Rim.popAdd P (j:=a-16) (by omega) (by omega)] at eq
  unfold Cube.Next.accepts Cube.Next.ledger endMask
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),eq,
    ite_eq_right (by decide:¬4=3)]

namespace State
variable (s:State a i P z) (hg:g=3 ∨ g=4)
include s

theorem marked (hg:g=3 ∨ g=4) :
    (early g).testBit (head i z) ↔ Regular.mark a g P := by
  have many:=s.many
  rcases hg with rfl|rfl
  · have :=monoPop (l:=6) P (show a-16≤a-15 by omega)
    rw [Regular.mark,ite_eq_left rfl,←Cube.Head.mark_ok s.lo s.view,early,ite_eq_left rfl]
    simp [west,show pop P 6 (a-15)≠0 by omega]
  rw [Regular.mark,ite_eq_right (by decide),Interval.Eight.Next.gTrig_read s.view,early,
    ite_eq_right (by decide)]
  simp [show pop P 6 (a-16)≠0 by omega]

theorem fixedRoof (l:7≤x) (u:x≤a-7+i) : Roof a (cut a 8 P x) := by
  have :=s.lo;have :=s.limit
  intro y t
  by_cases h:y<a+6
  · exact h
  have q:=s.cap y t.1;have e:=t.2;unfold D at e
  exact False.elim (s.gap y (by omega) (by omega) t.1)

theorem plenty (_l:x<a) : 3≤pop (cut a 8 P x) 6 (a-16) := by
  have :=s.lo
  have :=s.many
  by_cases r:6≤x ∧ x<a-16
  · by_cases p:P x
    · have :=Rim.dPop (a:=a) (c:=8) (by omega) r.1 r.2 p;omega
    rw [popEq (Q:=P) (by
      intro y b e;apply and_iff_left_of_imp
      intro t;have :x≠y:=fun d=>p (d.symm ▸ t);unfold D;omega)];omega
  rw [Rim.cPop (by omega) (by omega)];omega

theorem center (hg:g=3 ∨ g=4) (l:6≤x) (u:x<a-7) (p:P x) (cap:Roof a (cut a 8 P x)) :
    goodAt a 8 (Regular.mark a g) P x ↔ (endMask g (1-d0 i)).testBit (head i z) := by
  rw [goodAt,and_iff_right p]
  have :=Rim.dPop (a:=a) (c:=8) (by omega) l u p
  have :=s.parity
  exact terminal s.lo hg (s.view.center s.lo l u) cap (s.plenty (by omega)) (by omega)

theorem fixedCell (hg:g=3 ∨ g=4) (h:j≤i) :
    goodAt a 8 (Regular.mark a g) P (cell a (6+j)) ↔
    (lift 19 (6+j) (endMask g (d0 i))).testBit (head i z) := by
  have lo:=s.lo;have :=s.limit
  have e:=show cell a (6+j)=a-7+j by unfold cell;split <;> omega
  have p:=s.middle (cell a (6+j)) (by omega) (by omega)
  have v:=s.view.hit lo (by omega:6+j<19) ((s.view.read _ (by omega)).mpr p)
  rw [Cube.child,ite_eq_right (by omega)] at v
  rw [lift_ok (by omega) s.view.small,Bool.and_eq_true,s.view.read _ (by omega),goodAt,
    terminal lo hg v (s.fixedRoof (by omega) (by omega)) (s.plenty (by omega))
      (show pop (cut a 8 P (cell a (6+j))) 6 (a-7)%2=d0 i by
        rw [Rim.cPop (by omega) (by omega)];exact s.parity)]

theorem locked (hg:g=3 ∨ g=4) :
    (lock g i).testBit (head i z) ↔ Regular.mark a g P ∨
     (∃ x,7≤x ∧ x<a-7 ∧ goodAt a 8 (Regular.mark a g) P x) ∨
      ∃ j,j≤i ∧ goodAt a 8 (Regular.mark a g) P (cell a (6+j)) := by
  have :=s.lo;have :=s.limit
  rw [lock,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true,s.marked hg,or_assoc,some_eq]
  apply or_congr Iff.rfl
  apply or_congr
  · constructor
    · exact fun w=>⟨7,by omega,by omega,(s.center hg (by omega) (by omega)
        (s.middle 7 (by omega) (by omega)) (s.fixedRoof (by omega) (by omega))).mpr w⟩
    rintro ⟨x,l,u,w⟩
    exact (s.center hg (by omega) u w.1 (s.fixedRoof l (by omega))).mp w
  apply exists_congr
  intro j
  rw [Nat.lt_succ_iff]
  exact and_congr_right (fun t=>(s.fixedCell hg t).symm)
end State
#print axioms State.locked

end
end Interval.Eight.Rock
