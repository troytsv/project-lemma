import TinyEightLowRule
import EightJetDigits
namespace Interval.Eight.Rock
open Cube
noncomputable section
variable {a g i j k l m n r x y z b d : Nat} {P Q : Board}
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000


def site (a i k:Nat) :=
  if k<i then k else if k<i+6 then a-6+k else 2*a-13+k

structure Field (a i : Nat) (P : Board) : Prop where
  lo : 31≤a
  odd : a%2=1
  limit : i≤6
  front : Front a 8 allPts 0 P
  cap : ∀ x,P x → x<a+6 ∨ 2*a-7≤x ∧ x<2*a
  hole : ¬P i
  middle : ∀ x,i<x → x≤a-7+i → P x
  gap : ∀ x,a+i≤x → x<2*a-7+i → ¬P x

structure State (a i : Nat) (P : Board) (z:Nat) : Prop extends Field a i P where
  small : z<2^13
  bits : ∀ k,k<13 → (z.testBit k ↔ P (site a i k))

theorem concat (h:x<2^j) (l:y<2^k) : x+2^j*y<2^(j+k) := by
  have :=Nat.mul_le_mul_left (2^j) l
  rw [Nat.mul_succ] at this
  rw [Nat.pow_add]
  omega

theorem address (u:i≤6) (s:n<2^7) :
    addr i m n < 2^13 ∧ ∀ k, k<13 →
    ((addr i m n).testBit k = if k<i then m.testBit k else if k<i+6 then m.testBit (k+7) else n.testBit (k-6)) := by
  have b:=Nat.mod_lt m (Nat.two_pow_pos i)
  have c:=Nat.mod_lt (m/2^(i+7)) (Nat.two_pow_pos 6)
  have v:=concat b c
  have t:n/2^i<2^(7-i):=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr
    (by rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)];exact s)
  have h:=concat v t
  rw [show i+6+(7-i)=13 by omega] at h
  refine ⟨h,?_⟩
  intro k _
  rw [addr,Nat.add_comm,Nat.testBit_two_pow_mul_add _ v,Nat.add_comm (m%2^i),
    Nat.testBit_two_pow_mul_add _ b,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow,Nat.testBit_div_two_pow]
  by_cases e:k<i
  · simp [e,show k<i+6 by omega]
  by_cases l:k<i+6
  · simp [e,l,show k-i<6 by omega,show k-i+(i+7)=k+7 by omega]
  simp [e,l,show k-(i+6)+i=k-6 by omega]

theorem make (lo:31≤a) (o:a%2=1) (front:Front a 8 allPts 0 P)
    (cap:∀ z,P z → z<a+6 ∨ 2*a-7≤z ∧ z<2*a)
    (r:i≤6) (no:¬P i) (after:∀ j,i<j→j≤6→P j)
    (v:View a P m) (w:n=Jet.digits P (2*a-7) 7) (nh:0<n) :
    State a i P (addr i m n) := by
  subst n
  have g (x) (l:a+i≤x) (u:x<2*a-7+i) (p:P x) : False:=
    no (front.2.2 x p i trivial (by unfold D;omega))
  have t:∃ x,2*a-7+i≤x ∧ x<2*a ∧ P x:=by
    apply Classical.byContradiction
    intro h
    have e:=Jet.digEq (Q:=fun _=>False) (P:=P) (x:=2*a-7) (n:=7) (by
      intro j l
      refine ⟨False.elim,fun p=>?_⟩
      by_cases q:j<i
      · exact g _ (by omega) (by omega) p
      exact h ⟨_,by omega,by omega,p⟩)
    have zero (u:Nat):Jet.digits (fun _=>False) (2*a-7) u=0:=by
      induction u with
      | zero => rfl
      | succ k ih => simp [Jet.digits,ih,bit]
    rw [zero] at e;omega
  obtain ⟨y,l,u,p⟩:=t
  obtain ⟨s,h⟩:=address (m:=m) r (Jet.width P (2*a-7) 7)
  refine ⟨⟨lo,o,r,front,cap,no,?_,g⟩,s,?_⟩
  · intro x left right
    by_cases b:x≤6
    · exact after x left b
    exact front.2.2 y p x trivial (by unfold D;omega)
  intro k limit
  rw [h k limit,site]
  split
  · exact v.sees (by omega) (by unfold cell;split <;> omega)
  split
  · exact v.sees (by omega) (by unfold cell;split <;> omega)
  rw [Jet.digBit P _ (by omega),show 2*a-7+(k-6)=2*a-13+k by omega]

#print axioms make

end
end Interval.Eight.Rock
