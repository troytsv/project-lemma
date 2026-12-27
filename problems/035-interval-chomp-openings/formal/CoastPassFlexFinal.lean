import CoastPassFlexTop
import CoastPassFlex
import DuoPassJGate
namespace Screen.DuoPass
open Interval Layers Current.Wide.Arch Screen.Coast Screen.Coast.Narrow
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y b r t : Nat} {P Q : Board}
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000


theorem flexReplies (s : Bounds a c k n) (il : 4≤i) (ev : i%2=0) (ij : i<j) (u : j<n) (o : j%2=1) :
    Flex a c n i j := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  rintro x p ⟨z,l,t,h⟩
  unfold D at h
  by_cases y : 4*a+n<x
  · rw [show flexMove a n i j x=3*a+1 by unfold flexMove gapMove;repeat' split <;> try omega]
    exact Flex.onY s il ij u o y p
  by_cases g : 4*a<x
  · rw [show flexMove a n i j x=3*a+n+i by unfold flexMove gapMove;repeat' split <;> try omega]
    exact Flex.onX s il ev ij u o g (by omega) p
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have ne : b≠j := by have :=p.2;unfold D at this;omega
  by_cases e : b≤i ∧ b%2=0
  · rw [flexMove,ite_eq_right (by omega)]
    by_cases d : b=2
    · subst b;exact Y.Jump.gapTwo s il ij u o
    exact GapPass.Pivot.gapEven s il ev ij u o b (by omega) (by omega) (by omega)
  by_cases w : (b≤i ∧ b%2=1) ∨ (i<b ∧ b%2=0) ∨ n≤b
  · rw [show flexMove a n i j (3*a+b)=4*a+1 by unfold flexMove gapMove;repeat' split <;> try omega]
    exact Flex.low s il ev ij u o (by omega) (by omega) w
  by_cases near : max b j=n-1
  · rw [show flexMove a n i j (3*a+b)=4*a-1 by unfold flexMove gapMove;repeat' split <;> try omega]
    exact Flex.high s il ev ij u o (by omega) (by omega) (by omega) ne near
  rw [show flexMove a n i j (3*a+b)=4*a-2 by unfold flexMove gapMove;repeat' split <;> try omega]
  exact Flex.wide s il ev ij u o (by omega) (by omega) (by omega) ne (by omega)
#print axioms flexReplies
end
end Screen.DuoPass
