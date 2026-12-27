import EightHeadFrostEq
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

set_option exponentiation.threshold 2100
theorem copy_all (b:p<2^2048) (r m:Nat) :
    (copy p r).testBit m ↔ m<2^(11+r) ∧ p.testBit (m%2^11) := by
  induction r generalizing m with
  | zero =>
    rw [copy]
    by_cases t:m<2^11
    · rw [and_iff_right t,Nat.mod_eq_of_lt t]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega:2048≤m)))]
    simp [t]
  | succ r ih =>
    rw [copy,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih,ih,←Nat.add_assoc,Nat.pow_succ]
    by_cases u:m<2^(11+r)
    · rw [and_iff_right u,or_iff_left (by rintro ⟨k,_⟩;omega),
        and_iff_right (by omega)]
    have t:m%2^11=(m-2^(11+r))%2^11:=by
      conv => lhs;rw [←Nat.sub_add_cancel (Nat.le_of_not_gt u)]
      rw [Nat.pow_add,Nat.add_mul_mod_self_left]
    rw [or_iff_right (by rintro ⟨k,_⟩;omega),and_iff_right (Nat.le_of_not_gt u),←t]
    exact and_congr_left (by intro;omega)

theorem copy_ok (s:m<2^(12+y)) (b:p<2^2048) : (copy p (1+y)).testBit m = p.testBit (m%2^11) :=
  Bool.eq_iff_iff.mpr ((copy_all b _ _).trans (and_iff_right (by rwa [←Nat.add_assoc])))

theorem choose_ok (s:m<2^(12+y)) (ub:u<2^2048) (vb:z<2^2048) :
    (choose y u z).testBit m = if (odd y).testBit m then z.testBit (m%2^11) else u.testBit (m%2^11) := by
  rw [choose,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,copy_ok s ub,copy_ok s vb]
  cases (odd y).testBit m <;>cases u.testBit (m%2^11) <;> cases z.testBit (m%2^11) <;> decide

theorem small (hg:g=3∨g=4) (hy:y=2∨y=4) :
    spark g y<2^2048 ∧ zero g y<2^2048 ∧ one g y<2^2048 ∧ pick0 g y<2^2048 ∧ pick1 g y<2^2048 := by
  rcases hg with rfl|rfl <;>rcases hy with rfl|rfl <;> decide +kernel
end
end Interval.Eight.Frost
