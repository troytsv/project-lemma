import EightHeadNextBase
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

variable (lo:31≤a) (s:Stage a P) (v:View a (slide a allPts P) m) (step:Step a P)
include lo s v step

theorem playTop (u:i<19) :
    goodAt a 8 (Fedge a) P (a+cell a i) ↔
      m.testBit i ∧ (ledger (east a P) (pop P 0 a)).testBit (child m i) := by
  have p:m.testBit i ↔ P (a+cell a i):=by rw [v.read i u,slide,and_iff_right (by trivial:allPts _)]
  rw [goodAt,←p]
  refine and_congr_right (fun b=>?_ )
  have w:=v.hit lo u b
  rw [←shifted] at w
  rw [step _ (p.mp b) (Stage.cut lo s (by omega)) w,
    cPop (by omega) (by omega)]
  unfold east
  rw [cPop (by omega) (by unfold cell;split <;> omega)]

theorem playEast (l:a+(a-16)≤x) (u:x<a+(a-7)) (p:P x) :
    Loss a 8 (Fedge a) (cut a 8 P x) ↔
      0<east a P ∧ (ledger (east a P-1) (pop P 0 a)).testBit m := by
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (by omega:a≤x)
  have w:=v.center lo (by omega:6≤y) (by omega)
  rw [←shifted] at w
  have q:=dPop (a:=a) (c:=8) (by omega) l u p
  rw [step _ p (Stage.cut lo s (by omega)) w,cPop (by omega) (by omega)]
  unfold east
  rw [and_iff_right (by omega:0<pop P (a+(a-16)) (a+(a-7))),
    show pop (cut a 8 P (a+y)) (a+(a-16)) (a+(a-7))=pop P (a+(a-16)) (a+(a-7))-1 by omega]

theorem above :
    (∃ x,a≤x ∧ goodAt a 8 (Fedge a) P x) ↔
      (∃ j,j<19 ∧ m.testBit j ∧ (ledger (east a P) (pop P 0 a)).testBit (child m j)) ∨
      0<east a P ∧ (ledger (east a P-1) (pop P 0 a)).testBit m := by
  constructor
  · rintro ⟨x,l,w⟩
    by_cases h:x<a+6
    · exact .inl ⟨x-a,by omega,(playTop lo s v step (by omega)).mp (by
        rwa [cell,ite_eq_left (by omega),show a+(x-a)=x by omega])⟩
    by_cases t:x<a+(a-16)
    · exact False.elim (s.gap _ (by omega) t w.1)
    by_cases q:x<a+(a-7)
    · exact .inr ((playEast lo s v step (by omega) q w.1).mp w.2)
    have z:=s.cap _ w.1
    exact .inl ⟨x-(a+(a-13)),by omega,(playTop lo s v step (by omega)).mp (by
      rwa [cell,ite_eq_right (by omega),show a+(a-13+(x-(a+(a-13))))=x by omega])⟩
  rintro (⟨j,t,w⟩|⟨h,b⟩)
  · exact ⟨_,by omega,(playTop lo s v step t).mpr w⟩
  obtain ⟨x,l,u,p⟩:=popPoint (Nat.ne_of_gt h)
  exact ⟨x,by omega,p,(playEast lo s v step l u p).mpr ⟨h,b⟩⟩

#print axioms above
end
end Interval.Eight.Next
