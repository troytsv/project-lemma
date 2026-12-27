import EightHeadNextRead
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

def clear (keep:Nat→Bool) (m:Nat) : Nat → Nat
  | 0 => m
  | j+1 => clear keep (if keep j then m else if m.testBit j then m-2^j else m) j

theorem clear_le (f:Nat→Bool) (m n:Nat) : clear f m n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [clear];exact Nat.le_trans (ih _) (by split; exact Nat.le_refl _; split; exact Nat.sub_le ..; exact Nat.le_refl _)

theorem clear_bit (f:Nat→Bool) (m n j:Nat) :
    (clear f m n).testBit j ↔ m.testBit j ∧ (n≤j ∨ f j) := by
  induction n generalizing m with
  | zero => simp [clear]
  | succ n ih =>
    rw [clear,ih]
    by_cases e:n=j
    · subst j;cases d:f n <;> simp [Cube.swap]
    cases d:f n <;> simp [Cube.swap,Ne.symm e,show n+1≤j ↔ n≤j by omega]

theorem sieve_read (f:Nat→Bool) (p:Nat) (l:m<2^19) (h:n≤19) :
    (sieve f p n).testBit m = p.testBit (clear f m n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [sieve,clear]
    split
    · exact ih l (by omega)
    rw [dup_ok (by omega) l,ih (by split;exact Nat.lt_of_le_of_lt (Nat.sub_le ..) l; exact l) (by omega)]

theorem view_low (lo:31≤a) (v:View a (slide a allPts P) m) (u:x<7) :
    View a (slide a allPts (cut a 8 P x)) (clear (lowKeep x) m 19) := by
  refine ⟨Nat.lt_of_le_of_lt (clear_le ..) v.small,?_⟩
  intro j t
  rw [clear_bit,v.read _ t,or_iff_right (by omega:¬19≤j)]
  simp only [lowKeep,decide_eq_true_eq,slide,allPts,true_and,cut]
  apply and_congr_right;intro _
  unfold cell D;split <;> omega

theorem view_high (lo:31≤a) (v:View a (slide a allPts P) m) (l:5≤r) (u:r≤6) :
    View a (slide a allPts (cut a 8 P (a-7+r))) (clear (highKeep r) m 19) := by
  refine ⟨Nat.lt_of_le_of_lt (clear_le ..) v.small,?_⟩
  intro j t
  rw [clear_bit,v.read _ t,or_iff_right (by omega:¬19≤j)]
  simp only [highKeep,decide_eq_true_eq,slide,allPts,true_and,cut]
  apply and_congr_right;intro _
  unfold cell D;split <;> omega

theorem ledger_eq {e' n':Nat} (b:e%2=e'%2) (c:n%2=n'%2) : ledger e n=ledger e' n' := by
  unfold ledger;rw [b,c]

theorem east_low (lo:31≤a) (u:x<7) : east a (cut a 8 P x)=0 :=
  pop0 (by intro z l r p;have :=p.2;unfold D at this;omega)

theorem east_high (lo:31≤a) (l:a-2≤x) (u:x<a) :
    east a (cut a 8 P x)=east a P :=
  popEq (by intro z i t;exact and_iff_left (by unfold D;omega))
end
end Interval.Eight.Next
