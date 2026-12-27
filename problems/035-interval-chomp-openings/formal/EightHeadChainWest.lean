import EightHeadChainRows
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000


variable (s:Row a g P m) (lead:First a P t) (live:stock a P≠0)
include s

theorem changeCenter (p:P x) (l:6≤x) (u:x<a-7):
    (x<edge a g ∧ west a g (cut a 8 P x)=west a g P-1 ∧ east a g (cut a 8 P x)=east a g P) ∨
    (edge a g≤x ∧ west a g (cut a 8 P x)=west a g P ∧ east a g (cut a 8 P x)=east a g P-1 ∧
      0<east a g P):=by
  have b:=limits s
  unfold west east
  by_cases t:x<edge a g
  · have :=Rim.dPop (a:=a) (c:=8) (by omega) l t p
    exact .inl ⟨t,by omega,Rim.cPop (by omega) (by omega)⟩
  have :=Rim.dPop (a:=a) (c:=8) (by omega) (by omega:edge a g≤x) u p
  exact .inr ⟨by omega,Rim.cPop (by omega) (by omega),by omega,by omega⟩

include lead live

omit s in
theorem centerFirst (l:6≤x) (u:x<a-7): First a (cut a 8 P x) t:=by
  obtain ⟨b,d,p,h⟩:=lead.resolve_left live
  by_cases z:t<x+a
  · exact .inr ⟨b,d,⟨p,by unfold D;omega⟩,fun y i j q=>h y i j q.1⟩
  exact .inl (pop0 (by
    intro y i j q
    have :=q.2; unfold D at this
    exact h _ i (by omega) q.1))

theorem center_prior (step:Step a g P)
    (v:(slim (terminal g (west a g P-1) (east a g P))).testBit (m/64)):
    ∃ x,goodAt a 8 (Regular.mark a g) P x:=by
  obtain ⟨l,u,q,_⟩:=lead.resolve_left live
  have p:=forces s q u 6 (by omega) (by omega)
  have lo:=s.lo
  have b:=limits s
  have c:stock a (cut a 8 P 6)=0:=pop0 (by intro z i j r;have :=r.2;unfold D at this;omega)
  refine ⟨6,p,(step _ p (by omega) (s.v.center lo (by omega) (by omega)) (r:=t) (Or.inl c)).mpr ?_⟩
  obtain ⟨_,r,w⟩:=(changeCenter s p (by omega) (by omega)).resolve_right (fun h=>by have:=h.1;omega)
  rw [pos,r,w,pair,ite_eq_left (by omega)];exact v

theorem center_forbid (step:Step a g P) (win:pos a g P m t)
    (l:6≤x) (u:x<a-7) (p:P x): ¬Loss a 8 (Regular.mark a g) (cut a 8 P x):=by
  intro q
  have v:=s.v.center s.lo l u
  have b:=centerFirst lead live l u
  have z:=(step x p l v b).mp q
  have d:=(order s lead live).1
  have sm:=s.v.small
  rcases changeCenter s p l u with ⟨_,r,w⟩|⟨_,r,w,h⟩
  · rw [pos,r,w] at z
    apply predWest s.hg d (by omega:m/64<8192) win _ _ z
    intro a'
    have :=(order (childRow s l v) b a').1
    rw [r] at this;omega
  rw [pos,r,w] at z
  exact predEast s.hg d h win _ z
end
end Interval.Eight.Chain
