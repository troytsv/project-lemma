import ArchGateState
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem First.next (s : Size a c k n) (h : Ready a c P) (t : First a k P i)
    (p : v a k P%2=i%2) :
    ∃ x, i<x ∧ x<hi a ∧ P x ∧ ∀ j, i<j → j<x → ¬P j := by
  have :=t.low;have :=t.high
  apply popMin (l:=i+1)
  intro q
  unfold v at p
  rw [Rim.popAdd P (by omega : lo a k≤i+1) (by omega : i+1≤hi a),q,
    popfull (fun y l u=>prior s h t.on l (by omega) (by omega))] at p
  have :=s.odd;unfold lo at *;omega

theorem First.repair (s : Size a c k n) (h : Ready a c P) (u : P (hi a))
    (t : First a k P i) (p : v a k P%2=i%2) : moveTo a c k P (key a k) := by
  have :=t.low
  obtain ⟨x,l,g,b,d⟩:=t.next s h p
  obtain ⟨m,z,q,e⟩:=takeV s (by omega : lo a k≤x) (by omega) b
  rw [ite_eq_right (Nat.ne_of_lt g)] at e
  have y:=t.remains s l (by omega) b
  have f:w a k (cut a c P x)=1:=by
    refine popSingle (by omega : lo a k+a≤i+a) (by have :=t.high;omega : i+a<hi a+a) y.on ?_
    intro z v w p
    have r:=(q (z-a) (by omega) (by omega)).mp (by rw [Nat.sub_add_cancel (by omega)];exact p)
    by_cases e:z-a<i
    · exact False.elim (t.left _ (by omega) e r.1)
    by_cases j:i<z-a
    · exact False.elim (d _ j r.2 (prior s h r.1 (by omega) (Nat.le_refl _) (by omega)))
    omega
  exact ⟨_,by omega,b,z,.inr ⟨m.mpr ⟨u,Nat.ne_of_lt g⟩,by omega,i,y,by omega⟩⟩

theorem topV (s : Size a c k n) (p : P (hi a)) : w a k (cut a c P (hi a))=w a k P := by
  have :=s.big;have :=s.sum;have :=s.offset
  have t:=(takeV s (by unfold lo hi;omega : lo a k≤hi a) (Nat.le_refl _) p).2.2.1
  refine popEq ?_
  intro i l r
  have q:=(t (i-a) (by omega) (by omega)).trans (and_iff_left (by omega))
  rw [Nat.sub_add_cancel (by omega)] at q;exact q
#print axioms First.repair
end Gate
end
end Current.Wide.Arch

