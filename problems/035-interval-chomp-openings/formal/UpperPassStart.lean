import UpperPassInput
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem detect (t : slot a k m i x) (n : i≠15) : (∃ y, slot a k m i y ∧ P y) ↔ P x :=
  ⟨fun ⟨_,u,p⟩ => unique u t n ▸ p,fun p => ⟨x,t,p⟩⟩

def record (a c k : Nat) (P : Board) :=
  pack (front (board a c k P)) (back a (board a c k P))

theorem Input.code (h : Input a c k m P) : Code a k m P (record a c k P) := by
  have := h.s.arith
  intro i b
  unfold record
  rw [packing (frontBound _)]
  by_cases lo : i<8
  · rw [ite_eq_left lo,ite_eq_right (by omega : ¬i=15)]
    apply iff_of_true rfl
    by_cases u : i<5
    · exact ⟨a+k+i,by unfold slot; omega,h.wholeB _ (by omega) (by omega)⟩
    by_cases e : i=5
    · exact ⟨2*a-1,by unfold slot; omega,h.wholeB _ (by omega) (by omega)⟩
    exact ⟨2*a+k+i-7,by unfold slot; omega,h.wholeC _ (by omega) (by omega)⟩
  rw [ite_eq_right lo]
  by_cases mid : i<11
  · rw [ite_eq_left mid,ite_eq_right (by omega : ¬i=15),frontBit _ (by omega),frontCell h.s (by omega)]
    exact (detect (by unfold slot; omega) (by omega)).symm
  rw [ite_eq_right mid]
  by_cases low : i<15
  · rw [ite_eq_left low,ite_eq_right (by omega : ¬i=15)]
    exact iff_of_true rfl ⟨3*a+k+i-(m+11),by unfold slot; omega,h.strip _ (by omega) (by omega)⟩
  rw [ite_eq_right low]
  by_cases g : i=15
  · rw [ite_eq_left g,ite_eq_left g,h.center]
    have neg (b : Bool) : (!b)=true ↔ ¬b=true := by cases b <;> decide
    rw [neg,backBit h.s.size _ (by decide),backCell h.s (by decide),Nat.add_zero]
  rw [ite_eq_right g,ite_eq_right g,backBit h.s.size _ (by omega),backCell h.s (by omega)]
  exact (detect (by unfold slot; omega) (by omega)).symm

theorem Fresh.closes (h : Fresh a c k m P) :
    Five.closed (front (board a c k P)) (back a (board a c k P)) := by
  have := h.s.arith
  let X := board a c k P
  have eq (i j : Nat) (l : i≤j) (r : j<3) (p : X (a-3+(3+j))) : X i := by
    have y := (backCell h.s (P:=P) (i:=3+j) (by omega)).mp p
    exact (frontCell h.s (by omega)).mpr (h.legal.2.2 _ y _ (.inr (by omega)) (by unfold D; omega))
  have d (i j : Nat) (l : i≤j) (r : j<3) (b : ¬X i) : bit X (a+j)=0 := by
    rw [show a+j=a-3+(3+j) by omega]
    exact bit0 (mt (eq _ _ l r) b)
  have u := proper X (a-3); have v := proper X (a-2); have w := proper X (a-1)
  have x := proper X a; have y := proper X (a+1); have z := proper X (a+2)
  change Five.closed (front X) (back a X)
  simp only [Five.closed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  have g (i : Nat) (p : i<3) : front X / 2^i % 2=1 ↔ X i := by
    rw [←frontBit X p,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have d0 := g 0 (by decide); have d1 := g 1 (by decide); have d2 := g 2 (by decide)
  simp only [Nat.reducePow,Nat.div_one] at d0 d1 d2
  rw [d0,d1,d2]
  unfold back
  have alt {a b : Prop} (h : ¬a → b) : a ∨ b := (Classical.em a).imp id h
  refine ⟨⟨alt ?_,alt ?_⟩,alt ?_⟩
  · intro n; rw [show bit X a=0 from d 0 0 (by omega) (by omega) n,d 0 1 (by omega) (by omega) n,d 0 2 (by omega) (by omega) n]; omega
  · intro n; rw [d 1 1 (by omega) (by omega) n,d 1 2 (by omega) (by omega) n]; omega
  intro n; rw [d 2 2 (by omega) (by omega) n]; omega

end
end UpperPass
