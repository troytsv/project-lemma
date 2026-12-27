import EightHeadSpec
import EightHeadGround
namespace Interval.Eight.Head
open MiddlePass
open Rim hiding ground
noncomputable section
variable {a b i j x y z r : Nat} {P : Board}
set_option maxHeartbeats 1400000

structure Tips (a b : Nat) (P : Board) : Prop where
  field : closed a 8 P
  l : b<6
  near : P (a+b)
  far : P (a+(a-7)+b)
  span : ∀ z,P z → z<a ∨ z=a+b ∨ (a+(a-15)≤z ∧ z<a+(a-7)) ∨ z=a+(a-7)+b
  spare : pop P (a-7+b+1) a%2=0
  mid : pop P (a+(a-15)) (a+(a-7))%2=0
  n : ground a P%2=1

variable (s:EightHeadCore.Range a 8) (h:Tips a b P)
include s h

theorem Tips.together (p:P x) (l:a-7+b+1≤x) (u:x<a) :
    ∃ y,cut a 8 P x y ∧ Tips a b (duo a 8 P x y) := by
  have :=s.width;have :=h.l
  obtain ⟨y,i,j,g,ne⟩:=popOther l u p h.spare
  have q:cut a 8 P x y:=survives g ne (by omega)
  refine ⟨y,q,(h.field.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _),h.l,
    ⟨⟨h.near,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨h.far,by unfold D;omega⟩,by unfold D;omega⟩,fun z r=>h.span z r.1.1,?_,?_,?_⟩
  · have :=dPop (c:=8) (a:=a) (by omega) l u p
    have :=dPop (a:=a) (c:=8) (by omega) i j q;have :=h.spare
    unfold duo;omega
  · unfold duo;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
    exact h.mid
  have :=ground_one u p 8;have :=ground_one j q 8;have :=h.n
  unfold duo;omega

theorem Tips.identical (p:P x) (l:a+(a-15)≤x) (u:x<a+(a-7)) :
    ∃ y,cut a 8 P x y ∧ Tips a b (duo a 8 P x y) := by
  have :=s.width;have :=h.l
  obtain ⟨y,i,j,g,ne⟩:=popOther l u p h.mid
  have q:cut a 8 P x y:=survives g ne (by omega)
  refine ⟨y,q,(h.field.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _),h.l,
    ⟨⟨h.near,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨h.far,by unfold D;omega⟩,by unfold D;omega⟩,fun z r=>h.span z r.1.1,?_,?_,?_⟩
  · unfold duo;rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
    exact h.spare
  · have :=dPop (c:=8) (a:=a) (by omega) l u p
    have :=dPop (a:=a) (c:=8) (by omega) i j q;have :=h.mid
    unfold duo;omega
  unfold duo;rw [ground_zero (by omega),ground_zero (by omega)]
  exact h.n
end
end Interval.Eight.Head
