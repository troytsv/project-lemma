import TinyEightRewrite
import TinyEightLowSpec
import EightHeadChainSpec

namespace Interval.Eight.Tower
open Cube
variable {w i n k : Nat}

def frontBits (i:Nat) := if i<6 then 63-2^i else 63
def viewKey (i w:Nat) := 2^6*(w%2^(7+i))+frontBits i
def hiKey (i w:Nat) := (w/2^13)/2^i*2^i

theorem key_bit (l:i≤6) (w k:Nat) :
    (viewKey i w).testBit k ↔ (k<6 ∧ k≠i) ∨ (6≤k ∧ k<13+i ∧ w.testBit (k-6)) := by
  have pos:0<2^i:=Nat.pow_pos (by decide)
  have p:frontBits i<2^6:=by unfold frontBits;split <;>omega
  rw [viewKey,Nat.testBit_two_pow_mul_add _ p]
  split
  · rename_i h
    simp only [h,true_and,show ¬6≤k by omega,false_and,or_false]
    unfold frontBits
    split
    · have a:(63:Nat).testBit i:=by rw [show 63=2^6-1 by decide,Nat.testBit_two_pow_sub_one];simp [*]
      rw [erase a,show 63=2^6-1 by decide,Nat.testBit_two_pow_sub_one];simp [h]
    rw [show 63=2^6-1 by decide,Nat.testBit_two_pow_sub_one];simp [h,show k≠i by omega]
  rename_i h
  simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,h,false_and,false_or,
    show 6≤k by omega,true_and,show k-6<7+i ↔ k<13+i by omega]

theorem addr_bit (l:i≤6) (s0:w<2^20) (k:Nat) :
    (Rock.addr i (viewKey i w) (hiKey i w)).testBit k ↔
     k<i ∨ (i≤k ∧ k<i+6 ∧ w.testBit (k+1)) ∨ (i+6≤k ∧ k<13 ∧ w.testBit (k+7)) := by
  have pos:0<2^i:=Nat.pow_pos (by decide)
  let m:=viewKey i w
  let p:=m%2^i
  let q:=m/2^(i+7)%64
  have ps:p<2^i:=Nat.mod_lt _ (by omega)
  have s:2^i*q+p<2^(i+6):=by
    have qs:q<64:=Nat.mod_lt _ (by decide)
    rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le (by rw [Nat.mul_add,Nat.mul_one];omega:2^i*q+p<2^i*(q+1)) (Nat.mul_le_mul_left _ qs)
  unfold Rock.addr
  rw [Nat.add_comm, Nat.add_comm (m%2^i),Nat.testBit_two_pow_mul_add _ s]
  split
  · rename_i h
    rw [Nat.testBit_two_pow_mul_add _ ps]
    split
    · rename_i f
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,key_bit l]
      omega
    rename_i f
    unfold q m
    rw [show 64=2^6 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
      Bool.and_eq_true,decide_eq_true_eq,key_bit l,show k-i+(i+7)=k+7 by omega,
      show k+7-6=k+1 by omega]
    by_cases a:w.testBit (k+1)=true <;>simp [a] <;>omega
  rename_i h
  rw [hiKey,Nat.mul_div_cancel _ (by omega),Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,
    show k-(i+6)+i+13=k+7 by omega]
  by_cases d:k<13
  · simp [d,show ¬k<i by omega,h,show i+6≤k by omega]
  have z : w.testBit (k+7)=false := by
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s0 (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [d,h,z,show ¬k<i by omega]


def see (i k:Nat) :=
  if k<6 then (if k=i then 0 else sky 20) else if k<13+i then plane (k-6) 20 else 0

def seek (i k:Nat) :=
  if k<i then sky 20 else if k<i+6 then plane (k+1) 20 else if k<13 then plane (k+7) 20 else 0

theorem see_ok (l:i≤6) (s:w<2^20) (p:Nat) :
    (Packed.up 20 (see i) p 20).testBit w=p.testBit (viewKey i w) := by
  apply Packed.up_ok s _ _ (Nat.le_refl _)
  · intro k h v b r
    apply Bool.eq_iff_iff.mpr
    rw [key_bit l,see]
    by_cases u:k<6
    · rw [ite_eq_left u];split <;>simp [sky_ok b] <;>omega
    have p:=r (k-6) (by omega)
    simp [u,show 6≤k by omega]
    split
    · rw [plane_ok _ _ _ (by omega),p];simp [b];omega
    simp;omega
  intro k h
  apply Bool.eq_iff_iff.mpr
  rw [key_bit l,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s (Nat.pow_le_pow_right (by decide) h))]
  simp [show ¬k<6 by omega,show ¬k<13+i by omega]

theorem seek_ok (l:i≤6) (s:w<2^20) (p:Nat) :
    (Packed.down 20 (seek i) p 20).testBit w=p.testBit (Rock.addr i (viewKey i w) (hiKey i w)) := by
  apply Packed.down_ok s _ _ (Nat.le_refl _)
  · intro k _ _ v b r
    apply Bool.eq_iff_iff.mpr
    rw [addr_bit l s,seek]
    split
    · simp [sky_ok b,show k<i by omega]
    split
    · rw [plane_ok _ _ _ (by omega),r _ (by omega)]
      simp [b,show ¬k<i by omega,show i≤k by omega,show k<i+6 by omega,show ¬i+6≤k by omega]
    split
    · rw [plane_ok _ _ _ (by omega),r _ (by omega)]
      simp [b,show ¬k<i by omega,show i+6≤k by omega,show k<13 by omega,show ¬k<i+6 by omega]
    simp [show ¬k<i by omega,show ¬k<i+6 by omega,show ¬k<13 by omega]
  intro k h
  apply Bool.eq_iff_iff.mpr
  rw [addr_bit l s,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [show ¬k<i by omega,show ¬k<i+6 by omega,show ¬k<13 by omega]

end Interval.Eight.Tower
