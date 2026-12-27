import Transport
namespace UpperPass
open Interval Five
set_option maxRecDepth 3000

theorem erased {z i : Nat} (live : z.testBit i) (j : Nat) :
    (z - (1 <<< i)).testBit j ↔ z.testBit j ∧ j ≠ i := by
  let d := z / 2^i
  let l := z % 2^i
  have lo : l < 2^i := Nat.mod_lt _ (Nat.two_pow_pos _)
  have odd : d%2=1 := by simpa only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] using live
  have eq : z = 2^i*d + l := (Nat.div_add_mod _ _).symm
  have pd : 1 ≤ d := by
    apply Nat.le_of_not_gt; intro h
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)] at odd
    contradiction
  have sub : (d-1)/2=d/2 := by
    have h : ∀ x : Nat, 1≤x → x%2=1 → (x-1)/2=x/2 := by intro x p q; omega
    exact h _ pd odd
  have eq' : z - (1 <<< i) = 2^i*(d-1) + l := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left (2^i) pd
    rw [Nat.mul_one] at this
    omega
  rw [eq',eq,Nat.testBit_two_pow_mul_add _ lo,Nat.testBit_two_pow_mul_add _ lo]
  split
  · exact (and_iff_left (by omega : j≠i)).symm
  by_cases h : j=i
  · simp [h,Nat.testBit_zero]; omega
  obtain ⟨k,e⟩ : ∃k, j-i=k+1 := ⟨j-i-1,by omega⟩
  rw [e,Nat.testBit_succ,Nat.testBit_succ,sub,and_iff_left h]

def survive (i j : Nat) : Prop :=
  if i<5 then j<7+i ∨ 11+i≤j ∧ j<17+i
  else if i=5 then j<11 ∨ j=20
  else if i<11 then j<10+i
  else True

theorem deleted {z i : Nat} (live : z.testBit i) {j : Nat} (hj : j<21) :
    (deletion z i).testBit j ↔ z.testBit j ∧ j ≠ i ∧ survive i j := by
  have small : ∀ u : Fin 5, ∀ v : Fin 21,
      (low (7+u.val)+zone (11+u.val) (17+u.val)).testBit v.val ↔
        v.val<7+u.val ∨ 11+u.val≤v.val ∧ v.val<17+u.val := by decide
  have last : ∀ v : Fin 21, (low 11 + (1 <<< 20)).testBit v.val ↔ v.val<11 ∨ v.val=20 := by decide
  unfold deletion survive
  dsimp only
  split
  · rename_i h
    rw [Nat.testBit_and,Bool.and_eq_true,erased live,small ⟨i,h⟩ ⟨j,hj⟩,and_assoc]
  split
  · rw [Nat.testBit_and,Bool.and_eq_true,erased live,last ⟨j,hj⟩,and_assoc]
  split
  · rw [Nat.testBit_and,Bool.and_eq_true,erased live,low,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq,and_assoc]
  rw [erased live,and_true]
end UpperPass
