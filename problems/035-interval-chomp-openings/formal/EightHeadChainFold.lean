import EightHeadChainSpec
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

def pack (p:Nat) : Nat→Nat
  | 0 => p >>> 63
  | i+1 =>
    let w:=pack p i
    let b:=plane i 19
    (w &&& (sky 19 ^^^ b)) ||| ((w >>> (63*2^i)) &&& b)

def slim (p:Nat) := pack p 13 &&& sky 13

theorem gather (p:Nat) (n:Nat) (u:n≤13) (s:k+m<8192) (d:2^n ∣ k) (b:m<2^n):
    (pack p n).testBit (64*k+m)=p.testBit (64*(k+m)+63) := by
  induction n generalizing k m with
  | zero =>
    have z:m=0:=by omega
    rw [pack,Nat.testBit_shiftRight,show 63+(64*k+m)=64*(k+m)+63 by omega]
  | succ n ih =>
    have j:n<19:=by omega
    have w:64*k+m<2^19:=by omega
    have v:(64*k+m).testBit n=m.testBit n:=by
      obtain ⟨x,rfl⟩:=d
      rw [show 64*(2^(n+1)*x)+m=2^(n+1)*(64*x)+m by rw [←Nat.mul_assoc,Nat.mul_comm 64,Nat.mul_assoc],
        Nat.testBit_two_pow_mul_add _ b,ite_eq_left (by omega)]
    have t:=Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega:n≤n+1)) d
    rw [pack,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_xor,plane_ok _ _ _ j,sky_ok w,v,decide_eq_true w]
    by_cases q:m<2^n
    · rw [Nat.testBit_lt_two_pow q,ih (by omega) s t q];simp
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt q) b]
    simp only [Bool.and_true,Bool.true_xor,Bool.not_true,Bool.and_false,Bool.false_or]
    rw [show 63*2^n+(64*k+m)=64*(k+2^n)+(m-2^n) by omega,
      ih (by omega) (by omega) (Nat.dvd_add t (Nat.dvd_refl _)) (by rw [Nat.pow_succ] at b;omega),
      show k+2^n+(m-2^n)=k+m by omega]

theorem slim_ok (s:m<8192) (p:Nat) : (slim p).testBit m = p.testBit (64*m+63):=by
  have r:=gather (k:=0) p 13 (Nat.le_refl _) (by omega:0+m<8192) (Nat.dvd_zero _) s
  rw [slim,Nat.testBit_and,sky_ok (n:=13) s,Bool.and_true]
  simpa using r
#print axioms slim_ok
end
end Interval.Eight.Chain
