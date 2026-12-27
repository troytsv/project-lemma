import EightHeadChainRows
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000


variable (s:Row a g P m) (lead:First a P t) (live:stock a P≠0)
include s

theorem extra (p:P x) (l:a+6≤x) :
    View a (cut a 8 P x) m ∧
    west a g (cut a 8 P x)=west a g P ∧ east a g (cut a 8 P x)=east a g P ∧
    stock a (cut a 8 P x)+1=stock a P:=by
  have u:=s.cap _ p
  have d:=limits s
  refine ⟨⟨s.v.small,?_⟩,Rim.cPop (by omega) (by omega),Rim.cPop (by omega) (by omega),
      Rim.dPop (by omega) l u p⟩
  intro j t
  rw [s.v.read _ t,cut,and_iff_left (by unfold D cell;split <;>omega)]

include lead live
omit lead in
theorem extra_prior (step:Step a g P) (odd:stock a P%2=1)
    (v:(slim (terminal g (west a g P) (east a g P))).testBit (m/64)):
    ∃ x,goodAt a 8 (Regular.mark a g) P x:=by
  obtain ⟨x,l,_,p⟩:=popPoint live
  obtain ⟨w,r,b,e⟩:=extra s p l
  obtain ⟨z,h⟩:=first a (cut a 8 P x)
  refine ⟨x,p,(step x p (by omega) w h).mpr ?_⟩
  rw [pos,r,b,pair,ite_eq_left (by omega)]
  exact v

theorem extra_forbid (step:Step a g P) (win:pos a g P m t)
    (l:a+6≤x) (p:P x) : ¬Loss a 8 (Regular.mark a g) (cut a 8 P x):=by
  intro q
  obtain ⟨w,r,b,e⟩:=extra s p l
  obtain ⟨z,h⟩:=first a (cut a 8 P x)
  have u:=(step x p (by omega) w h).mp q
  have d:=(order s lead live).1
  by_cases no:stock a (cut a 8 P x)=0
  · rw [pos,r,b] at u
    have v:=(different (n:=stock a (cut a 8 P x)) s.hg d d (by omega) win)
    apply v
    rw [pair,ite_eq_left (by omega)]
    rwa [pair,ite_eq_left (by omega)] at u
  have a':=(order (childRow s (by omega) w) h no).1
  rw [r] at a'
  rw [pos,r,b] at u
  exact different s.hg d a' (by omega) win u
end
end Interval.Eight.Chain
