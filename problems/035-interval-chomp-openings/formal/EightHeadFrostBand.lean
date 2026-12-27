import EightHeadFrostCore
import EightHeadFrostStep
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000


variable (lo:31≤a) (hy:y=2∨y=4) (f:Fibre a y P m w)
include lo hy f
theorem locate (q:P x) :
    (y+7≤x ∧ x<a-6+y) ∨ (∃ i,i<12+y ∧ x=slot a y i) ∨ (∃ j,j<7 ∧ x=upper a y j) := by
  have neq:x≠y:=by intro d;exact f.hole (d ▸ q)
  rcases f.cap x q with u|⟨l,t⟩
  · by_cases c:x<6
    · by_cases r:x<y
      · exact .inr (.inl ⟨x,by omega,by rw [slot,ite_eq_left (by omega),ite_eq_left r]⟩)
      exact .inr (.inl ⟨x-1,by omega,by rw [slot,ite_eq_left (by omega),ite_eq_right (by omega)];omega⟩)
    by_cases t:x<y+7
    · exact .inr (.inl ⟨x+5,by omega,by rw [slot,ite_eq_right (by omega),ite_eq_right (by omega)];omega⟩)
    by_cases b:x<a-6+y
    · exact .inl ⟨by omega,b⟩
    exact .inr (.inl ⟨x-(a-11+y),by omega,by rw [slot,ite_eq_right (by omega),ite_eq_left (by omega)];omega⟩)
  exact .inr (.inr ⟨x-(2*a-7+y),by omega,by unfold upper;omega⟩)

theorem clash_ok (o:a%2=1) (hg:g=3∨g=4) :
    (clash g y).testBit m ↔ Regular.mark a g P ∨
      ∃ x,y+7≤x ∧ x<a-6+y ∧ goodAt a 8 (Regular.mark a g) P x := by
  rw [clash,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true,spark_ok lo hg hy f,
      edges_ok lo hy f o hg,or_assoc]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro (p|⟨x,l,u,b⟩)
    · exact ⟨y+7,by omega,by omega,(middle_ok lo hy f o hg (by omega) (by omega)).mpr p⟩
    exact ⟨x,by omega,u,b⟩
  rintro ⟨x,l,u,b⟩
  by_cases t:x<a-7
  · exact .inl ((middle_ok lo hy f o hg l t).mp b)
  exact .inr ⟨x,by omega,u,b⟩
end
end Interval.Eight.Frost
