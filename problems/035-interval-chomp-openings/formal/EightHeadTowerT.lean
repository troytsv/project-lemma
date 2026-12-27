import EightHeadTowerView
namespace Interval.Eight.Tower
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p t u w x y z : Nat} {s:Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

def code (k t:Nat) := if k%2=0 then 0 else 2-t%2

variable (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) (r:Row a P w)
include lo o hg r
theorem take (l:7≤x) (u:x<a-7) (f:Chain.First a P t):
    Loss a 8 (Regular.mark a g) (cut a 8 P x) ↔
      (chainMask g 1 (code (Chain.stock a (cut a 8 P x)) (t-a))).testBit (w%8192) := by
  have c:=r.full x u
  have d:Chain.First a (cut a 8 P x) t:=by
    by_cases z:Chain.stock a (cut a 8 P x)=0
    · exact .inl z
    obtain ⟨j,i,b,p⟩:=popPoint z
    have e:=p.2;unfold D at e
    have k:Chain.stock a P≠0:=by
      have q:=Rim.dPop (a:=a) (c:=8) (by omega) i b p.1
      unfold Chain.stock;omega
    obtain ⟨h,y,w,gap⟩:=f.resolve_left k
    have t':t≤j:=by by_cases h':t≤j;exact h';exact False.elim (gap j i (by omega) p.1)
    exact .inr ⟨h,y,⟨w,by unfold D;omega⟩,fun k l b v=>gap k l b v.1⟩
  have a':pop (cut a 8 P x) 6 (a-7)%2=1:=by
    have z:=Rim.dPop (a:=a) (c:=8) (l:=6) (by omega) (by omega) u c
    rw [popfull (fun i _ t=>r.full i t)] at z;omega
  have many:4≤Chain.west a g (cut a 8 P x):=by
    have e:14≤Chain.edge a g ∧ Chain.edge a g≤a-7:=by unfold Chain.edge;split <;> omega
    have p:=popfull (l:=6) (r:=Chain.edge a g) (P:=P) (by intro z _ k;exact r.full z (by omega))
    unfold Chain.west
    by_cases t:x<Chain.edge a g
    · have :=Rim.dPop (a:=a) (c:=8) (l:=6) (by omega) (by omega) t c;omega
    rw [Rim.cPop (by omega) (by omega)];omega
  have v:=(Row.view lo r).center lo (by omega) u
  have full (i) (h:i<6) : cut a 8 P x i:=⟨r.full _ (by omega),by unfold D;omega⟩
  have cap (i) (p:cut a 8 P x i):i<2*a-7:=by
    have:=r.cap i p.1;have c:=p.2;unfold D at c;omega
  rw [Chain.major lo hg (r.front.cutAt (by omega)) full cap v d many,a',
    show viewKey 6 w/64=w%8192 by rw [viewKey,show frontBits 6=63 by decide];omega,chainMask,code]
  split
  · rename_i z;rw [z];simp [Chain.stable,Chain.z4]
  rename_i z
  rw [ite_eq_right (by omega),show (2-(t-a)%2)%2=(t-a)%2 by omega,
    show Chain.stock a (cut a 8 P x)%2=1 by omega]
end
end Interval.Eight.Tower
