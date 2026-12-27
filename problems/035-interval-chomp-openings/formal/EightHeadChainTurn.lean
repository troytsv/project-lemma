import EightHeadChainWest
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

variable (s:Row a g P m) (lead:First a P t) (live:stock a P≠0)
include s lead live
theorem after (eq:(west a g P+east a g P)%2=(t-a)%2):
    ∃ x,t-a<x ∧ x<a-7 ∧ P x ∧ (∀ y,t-a<y → y<x → ¬P y) ∧ stock a (cut a 8 P x)=1 := by
  obtain ⟨l,u,p,b⟩:=lead.resolve_left live
  have h:pop P 6 (a-7)=west a g P+east a g P := Rim.popAdd P (by have:=limits s;omega) (limits s).2
  have c:pop P (t-a+1) (a-7)≠0:=by
    rw [Rim.popAdd P (j:=t-a+1) (by omega) (by omega),popfull (l:=6) (r:=t-a+1)
      (by intro z i j;exact forces s p u z (by omega) (by omega))] at h
    omega
  obtain ⟨y,i,j,q⟩:=popPoint c
  obtain ⟨x,d,w,z,k⟩:=least q i
  refine ⟨x,d,by omega,z,k,popSingle l u ⟨p,by unfold D;omega⟩ ?_⟩
  intro v v1 v2 r
  have e:=r.2;unfold D at e
  by_cases a':v<t
  · exact False.elim (b v v1 a' r.1)
  by_cases a':t<v
  · exact False.elim (k (v-a) (by omega) (by omega) (forces s r.1 v2 _ (by omega) (by omega)))
  omega

theorem turnPrior (step:Step a g P) (eq:(west a g P+east a g P)%2=(t-a)%2)
    (v:(turn g (west a g P) (east a g P) ((t-a)%2)).testBit (m/64)):
    ∃ x,goodAt a 8 (Regular.mark a g) P x:=by
  obtain ⟨x,b,u,p,k,one⟩:=after s lead live eq
  obtain ⟨l,w,q,_⟩:=lead.resolve_left live
  have t6:6≤x:=by omega
  have c:=s.v.center s.lo t6 u
  have d:=centerFirst lead live t6 u
  refine ⟨x,p,(step _ p t6 c d).mpr ?_⟩
  rw [pos,pair,one,ite_eq_right (by decide)]
  rcases changeCenter s p t6 u with ⟨_,i,j⟩|⟨r,i,j,h⟩
  · have a':=(order (childRow s t6 c) d (by omega)).1
    rw [i] at a'
    rw [turn,ite_eq_left (by omega)] at v
    rwa [i,j]
  have z:=limits s
  have e:4≤west a g P ∨ (west a g P=3 ∧ (t-a)%2=0) ∨ west a g P≤(t-a)%2+1 := by
    unfold west
    by_cases tt:t-a<edge a g
    · rw [Rim.popAdd P (j:=t-a+1) (by omega) (by omega),
        popfull (l:=6) (r:=t-a+1) (by intro y _ y2;exact forces s q w y (by omega) (by omega)),
        pop0 (by intro y i j;exact k y i (by omega))]
      omega
    rw [popfull (by intro y _ y2;exact forces s q w y (by omega) (by omega))];omega
  rw [turnEast s.hg (order s lead live).1 h e eq] at v
  rwa [i,j]
end
end Interval.Eight.Chain
