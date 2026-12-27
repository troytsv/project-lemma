import EightHeadChain
import TinyEightTowerSpec
namespace Interval.Eight.Tower
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {s:Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

theorem Row.view (lo:31≤a) (r:Row a P w) : View a P (viewKey 6 w) := by
  constructor
  · rw [viewKey,show frontBits 6=63 by decide];omega
  intro i u
  rw [key_bit (by decide:6≤6)]
  by_cases l:i<6
  · rw [cell,ite_eq_left l];exact iff_of_true (.inl ⟨l,by omega⟩) (r.full i (by omega))
  rw [r.read (i-6) (by omega),cell,ite_eq_right l,pt,ite_eq_left (by omega),
    show a-7+(i-6)=a-13+i by omega]
  simp [l,show 6≤i by omega,show i<13+6 by omega]

theorem shape (a:Nat) (P:Board):∃ s,Shape a P s:=by
  obtain ⟨t,h⟩:=Chain.first a P
  exact ⟨_,t,h,rfl⟩
#print axioms Row.view
#print axioms shape
end
end Interval.Eight.Tower
