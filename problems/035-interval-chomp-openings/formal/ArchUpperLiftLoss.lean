import ArchUpperThin
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Upper
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
theorem Lift.loss (s : Size a c k n) (o : n%2=1) (w : 2*n≤k+1) (f : Foundation a c k n)
    (g : Portable a c k n) (h : Lift a c k n j P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  induction u : mass a k j P using Nat.strongRecOn generalizing P with
  | ind z ih =>
    have :=h.hi
    refine .all id ?_
    intro x p
    have b:=h.bound x p
    by_cases e : x≤2*a ∨ 2*a+n+j≤x ∧ x≤3*a
    · exact h.under s g e p
    by_cases r : x<3*a
    · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
      exact h.middle s o w f p (by omega) (by omega)
    by_cases v : x<3*a+k+j+1
    · have t:=(h.first _ (by omega) v).mp p
      have d:=h.exit s g (by omega : 3*a<x) t
      exact .pick d.2.1 d.2.2
    by_cases t : x<4*a
    · obtain ⟨y,l₁,u₁,q₁,d₁⟩:=popOther (by omega : 3*a+k+1≤x) t p h.ends
      obtain ⟨w₁,m₁⟩:=h.drop s p q₁ d₁ (.inl ⟨by omega,t,l₁,u₁⟩)
      refine .pick (x:=y) ⟨q₁,by unfold D;omega⟩ ?_
      exact ih _ (u ▸ m₁) w₁ rfl
    obtain ⟨y,l₁,u₁,q₁,d₁⟩:=popOther (by omega : 4*a≤x) b p h.roof
    obtain ⟨w₁,m₁⟩:=h.drop s p q₁ d₁ (.inr ⟨by omega,b,l₁,u₁⟩)
    refine .pick (x:=y) ⟨q₁,by unfold D;omega⟩ ?_
    exact ih _ (u ▸ m₁) w₁ rfl
#print axioms Lift.loss
end Upper
end
end Current.Wide.Arch

