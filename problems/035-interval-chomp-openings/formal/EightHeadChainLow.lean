import EightHeadChainRows
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

theorem old (lo:31≤a) (hg:g=3∨g=4) (cap:Roof a P) (v:View a P m) :
    Loss a 8 (Regular.mark a g) P ↔
      (terminal g (west a g P) (east a g P)).testBit m:=by
  rcases hg with rfl|rfl
  · exact Cube.Head.terminal lo cap v
  exact Cube.Next.terminal lo cap v

variable (s:Row a g P m)
include s

theorem empty (h:stock a P=0) (t:Nat):
    Loss a 8 (Regular.mark a g) P ↔ pos a g P m t:=by
  have b:Roof a P:=by
    intro x p
    have u:=s.cap _ p
    by_cases r:x<a+6
    · exact r
    have z:=Rim.dPop (a:=a) (c:=8) (l:=a+6) (by omega) (by omega) u p
    unfold stock at h;omega
  rw [old s.lo s.hg b s.v,pos,pair,ite_eq_left (by omega),packed s]

theorem lawLow (h:i<6) :
    (lift 19 i (jam 19 (terminal g (west a g P) (east a g P)) (6-i))).testBit m ↔
    goodAt a 8 (Regular.mark a g) P i:=by
  have p:=s.full i h
  have v:=s.v.hit s.lo (i:=i) (by omega) ((s.v.sees (by omega:i<19) (ite_eq_left h)).mpr p)
  rw [cell,ite_eq_left h] at v
  have b:Roof a (cut a 8 P i):=by
    intro z w;have :=s.cap _ w.1;have d:=w.2;unfold D at d;omega
  have low:=(limits s)
  have y:=s.v.small
  rw [lift_ok (by omega) s.v.small,Bool.and_eq_true,and_iff_right
      ((s.v.sees (by omega:i<19) (ite_eq_left h)).mpr p),goodAt,and_iff_right p,old s.lo s.hg b v,
      jam_ok (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le ..) y),child,ite_eq_left h,
      show 19-(6-i)=13+i by omega]
  unfold west east
  rw [Rim.cPop (by omega) (by omega),Rim.cPop (by omega) (by omega)]

theorem danger_ok (h:stock a P≠0) :
    (danger g (west a g P) (east a g P)).testBit (m/64) ↔
      Regular.mark a g P ∨ ∃ i,i<6 ∧ goodAt a 8 (Regular.mark a g) P i:=by
  obtain ⟨t,l,u,p⟩:=popPoint h
  have d:=limits s
  have r:0<west a g P:=by
    have q:=forces s p u 6 (by omega) (by omega)
    have :=Rim.dPop (a:=a) (c:=8) (l:=6) (r:=edge a g) (by omega) (by omega) (by omega) q
    unfold west;omega
  rw [danger,packed s,Nat.testBit_or,Bool.or_eq_true,some_eq]
  refine or_congr ?_ (exists_congr fun _=>and_congr_right (fun b=>lawLow s b))
  rcases s.hg with rfl|rfl
  · have h:Cube.west a P≠0:=Nat.ne_of_gt r
    rw [low,ite_eq_left rfl,Regular.mark,ite_eq_left rfl,←Cube.Head.mark_ok s.lo s.v,
      or_iff_right (fun z=>h z.1)]
  have h:pop P 6 (a-16)≠0:=Nat.ne_of_gt r
  rw [low,ite_eq_right (by decide),Regular.mark,ite_eq_right (by decide),Interval.Eight.Next.gTrig_read s.v,
    or_iff_left (fun z=>h z.1)]
end
end Interval.Eight.Chain
