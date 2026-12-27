import EightQuietVScan
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem plain (h:n<128) (hy:y≤6) (d:v%2^y=0) (g u:Nat) :
    (Tower.early g y).testBit (address u n)= first g y v u n := by
  apply Bool.eq_iff_iff.mpr
  have z:=size h u
  rw [Tower.early,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
    Nat.testBit_and,Bool.and_eq_true,Tower.inv_ok z,Tower.below_ok,
    Tower.see_ok hy z,Tower.seek_ok hy z,first,ite_eq_left d]
  rw [show 8192*n+(127+128*(u%64))=address u n by unfold address;omega]
  by_cases e:address u n<2^(13+y) <;> simp only [e,true_and,not_true,false_and,or_false,false_or,not_false_eq_true,↓reduceIte]

theorem stripeAt (test:Nat→Bool) (k j n:Nat) :
    (stripe test k j).testBit n ↔ n<k*j ∧ test (k*(n/k)) := by
  induction j with
  | zero=>simp [stripe]
  | succ j ih=>
    rw [stripe,Nat.testBit_or,Bool.or_eq_true,ih,Nat.mul_succ]
    have b:k*j≤n→n<k*j+k→n/k=j:=by
      intro l t;have p:k>0:=by omega
      have v:=(Nat.le_div_iff_mul_le p).mpr (by rw [Nat.mul_comm];exact l:j*k≤n)
      have u:=(Nat.div_lt_iff_lt_mul p).mpr (by rw [Nat.mul_comm,Nat.mul_succ];exact t:n< (j+1)*k)
      omega
    by_cases t:k*j≤n ∧ n<k*j+k
    · rw [b t.1 t.2];split <;>simp [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one, *] <;>omega
    have z:n<k*j+k ↔ n<k*j:=by omega
    have r:¬(k*j≤n ∧ n-k*j<k):=by omega
    split <;>simp [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,z,r] <;>omega

theorem lineAt (h:n<128) (hy:y<7) (g v u:Nat) :
    (line g y v u).testBit n = first g y v u n := by
  unfold line
  split
  · rename_i d;rw [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,Nat.testBit_shiftRight,
      Nat.add_comm _ n,take_at h,plain h (by omega) d]
  rename_i d
  apply Bool.eq_iff_iff.mpr
  rw [stripeAt,←Nat.pow_add,show y+(7-y)=7 by omega,and_iff_right h,first,first,
      ite_eq_right d,ite_eq_right d,Nat.mul_comm (2^y),Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

end
end Interval.Eight.Little
