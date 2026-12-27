import EightHeadChainTurn
import EightHeadChainLow
import EightHeadChainHigh
import EightHeadChainExtra
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

variable (s:Row a g P m) (lead:First a P t)
include s lead

theorem play (live:stock a P≠0) (step:Step a g P):
    Loss a 8 (Regular.mark a g) P ↔ pos a g P m t := by
  have u:=s.v.small
  have read:=readEq s.hg (order s lead live).1 (by omega:m/64<8192) (east a g P) (stock a P)
  rw [danger_ok s live,high_ok s lead step] at read
  rw [recursion]
  constructor
  · rintro ⟨no,none⟩
    exact read.mpr ⟨by rintro (p|⟨x,_,h⟩);exact no p;exact none ⟨x,h⟩,
      fun b=>none (center_prior s lead live step b),
      fun ⟨p,q⟩=>none (extra_prior s live step p q),
      fun ⟨⟨_,q⟩,v⟩=>none (turnPrior s lead live step q v),
      fun ⟨x,_,_,h⟩=>none ⟨x,h⟩⟩
  intro win
  obtain ⟨no,_,_,_,q⟩:=read.mp win
  have lo:=s.lo
  refine ⟨fun h=>no (.inl h),?_⟩
  rintro ⟨x,p,h⟩
  by_cases l:x<6
  · exact no (.inr ⟨x,l,p,h⟩)
  by_cases b:x<a-7
  · exact center_forbid s lead live step win (by omega) b p h
  by_cases t:x<a+6
  · exact q ⟨x,by omega,t,p,h⟩
  exact extra_forbid s lead live step win (by omega) p h

theorem rowResult : Loss a 8 (Regular.mark a g) P ↔ pos a g P m t:=by
  induction e:count P (2*a) using Nat.strongRecOn generalizing P m t with
  | ind n ih =>
    by_cases h:stock a P=0
    · exact empty s h t
    apply play s lead h
    intro x p l q r v b
    exact ih _ (e ▸ dropSize a 8 p (2*a) (by have:=s.cap x p;omega)) (childRow s l v) b rfl

theorem rowRead : Loss a 8 (Regular.mark a g) P ↔ answer g (west a g P) (east a g P) (stock a P) (t-a) m := by
  rw [rowResult s lead,pos,answer]
  split
  · have z:stock a P=0:=by
      by_cases h:stock a P=0
      · exact h
      have :=(order s lead h).1;omega
    rw [pair,ite_eq_left (by omega),packed s]
  rw [chosen,pair_eq s.hg (by omega)]
  unfold table
  simp only [Nat.mod_mod]

#print axioms rowResult
end
end Interval.Eight.Chain
