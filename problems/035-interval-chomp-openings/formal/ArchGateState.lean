import ArchGateCuts
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem ridgeSmall (s : Size a c k n) (h : Ridge a c k n P) :
    ¬P (hi a) ∧ ¬P (hi a+a) := by
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.wide
  obtain ⟨d,_,_⟩:=ridgeTop s h
  constructor <;>intro p <;>exact d (h.toReady.down s (by omega) p (by unfold D hi;omega))

theorem ridgeAvoid (s : Size a c k n) (h : Ridge a c k n P)
    (e : even a k P) : ¬moveTo a c k P (even a k) := by
  rintro ⟨x,l,u,p⟩
  obtain ⟨b,d⟩:=ridgeSmall s h
  unfold even at *
  rcases highCases s h.toRail l u with ⟨v₁,v₂⟩|⟨i,i₁,i₂,rfl⟩
  · have z:x≠hi a:=fun y=>b (y ▸ u)
    have t:=(takeV s l v₂ u).2.2.2
    rw [ite_eq_right z] at t;omega
  have z:i≠hi a:=fun y=>d (y ▸ u)
  have t:=(takeW s i₁ i₂ u).2.2.2
  rw [ite_eq_right z] at t;omega

theorem leastV (s : Size a c k n) (h : Ready a c P) (u : v a k P%2=1) :
    ∃ x, lo a k≤x ∧ x<hi a ∧ P x ∧ w a k (cut a c P x)=0 := by
  unfold v at u
  obtain ⟨x,l,r,p,m⟩:=popMin (P:=P) (l:=lo a k) (r:=hi a) (by omega)
  have b:=(takeV s l (by omega) p).2.2.1
  refine ⟨x,l,r,p,pop0 ?_⟩
  intro y d g q
  have z:=(b (y-a) (by omega) (by omega)).mp (by rw [Nat.sub_add_cancel (by omega)];exact q)
  exact m (y-a) (by omega) z.2 (prior s h z.1 (by omega) (Nat.le_refl _) (by omega))

theorem ridgeReturn (s : Size a c k n) (h : Ridge a c k n P)
    (e : ¬even a k P) : moveTo a c k P (even a k) := by
  unfold even at *
  by_cases b : v a k P%2=1
  · obtain ⟨x,l,r,p,m⟩:=leastV s h.toReady b
    have t:=(takeV s l (by omega) p).2.2.2
    rw [ite_eq_right (Nat.ne_of_lt r)] at t
    exact ⟨_,l,p,by omega⟩
  obtain ⟨i,t⟩:=pickW (a:=a) (k:=k) (P:=P) (by omega)
  have :=t.high;have :=t.low
  obtain ⟨_,_,g,d⟩:=takeW s t.low (by omega) t.on
  rw [ite_eq_right (Nat.ne_of_lt t.high)] at d
  exact ⟨i+a,by omega,t.on,by omega⟩
#print axioms ridgeAvoid
#print axioms ridgeReturn
end Gate
end
end Current.Wide.Arch

