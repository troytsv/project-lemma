import NearLineMiddleSwitchLower
import NearLineMiddleAnchorExtTwo
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Case (a c q v x : Nat) (P : Board) extends Frame a c P where
  pos : 1≤q
  odd : q%2=1
  beginAt : q+3≤v
  top : v≤c-4
  even : v%2=0
  lower : a+(c-2)<x
  upper : x<a+(c-1+q)
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠a+(c-1+q) ∧ z≠x ∧ z≠a+v)
  line : ∀ z,2*a≤z → z<3*a → (P z ↔ z<2*a+v)
  tail : ∀ z,P z → 3*a≤z → 3*a+q≤z ∧ z<3*a+v
  kind : (∀ z,3*a≤z → z<3*a+v → (P z ↔ 3*a+q+1≤z ∧ z<3*a+v-1)) ∨
    v=q+3 ∧ ∀ z,3*a≤z → z<3*a+v → (P z ↔ z=3*a+q)

theorem OddHigh.caseAt (s : Size a c) (u : OddHigh a c q v P)
    (l : a+(c-2)<x) (r : x<a+(c-1+q)) : Case a c q v x (duo a c P x (a+v)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have := u.pos;have := u.odd;have := u.beginAt;have := u.top;have := u.even
  have ke : k a c=a+1-c := rfl
  have n (z : Nat) (l : 3*a≤z) (d : z<3*a+v) : duo a c P x (a+v) z ↔ P z := by
    rw [duoEq];apply and_iff_left_of_imp;intro p
    have :=u.roof _ p l;unfold D;omega
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.pos,u.odd,u.beginAt,u.top,u.even,l,r,?_,?_,?_,?_⟩
  · intro z b d;rw [duoBefore (by omega) (by omega),u.row z b d]
  · intro z b d;rw [duoEq,u.line z b d];unfold D;omega
  · intro z p b;have :=u.roof _ p.1.1 b;have :=p.2;unfold D at this;omega
  rcases u.kind with g|⟨f,g⟩
  · exact .inl (fun z b d=>(n _ b d).trans (g _ b d))
  exact .inr ⟨f,fun z b d=>(n _ b d).trans (g _ b d)⟩

#print axioms OddHigh.caseAt
end
end NearPass.Switch
