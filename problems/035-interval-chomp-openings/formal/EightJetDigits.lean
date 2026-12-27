import EightJetVerify
namespace Interval.Eight.Jet
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2100000
variable {a j t x y z i n b r d : Nat} {P Q : Board}


theorem width (P : Board) (x n : Nat) : digits P x n < 2^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,Nat.pow_succ]
    rcases digit P (x+n) with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> simp <;> omega

theorem digBit (P : Board) (x : Nat) (h : i<n) :
    (digits P x n).testBit i ↔ P (x+i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have w :=width P x n
    rw [digits]
    by_cases b : i=n
    · subst i
      have y:=Nat.testBit_lt_two_pow w
      rcases digit P (x+n) with ⟨q,t⟩|⟨q,t⟩
      · rw [q,Nat.one_mul,Nat.add_comm,Nat.testBit_two_pow_add_eq,y];simp [t]
      rw [q,Nat.zero_mul,Nat.add_zero,y];simp [t]
    have l : i<n := by omega
    rcases digit P (x+n) with ⟨q,t⟩|⟨q,t⟩
    · rw [q,Nat.one_mul,Nat.add_comm,Nat.testBit_two_pow_add_gt l];exact ih l
    rw [q,Nat.zero_mul,Nat.add_zero];exact ih l

theorem equalEntry (w : Q x ↔ P x) : bit Q x=bit P x := by
  by_cases t : P x
  · rw [bit1 t,bit1 (w.mpr t)]
  rw [bit0 t,bit0 (mt w.mp t)]

theorem digEq (h : ∀ i,i<n → (Q (x+i) ↔ P (x+i))) : digits Q x n=digits P x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,digits,ih (fun i e=>h i (by omega))]
    rw [equalEntry (h n (by omega))]

theorem digFull (h : ∀ i,i<n → P (x+i)) : digits P x n=2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,ih (fun i e=>h i (by omega)),bit1 (h n (by omega)),Nat.pow_succ,Nat.one_mul]
    have :=Nat.two_pow_pos n;omega

theorem digDrop (l : i<n) (p : P (x+i)) (r : ∀ j,j<n → (Q (x+j) ↔ P (x+j) ∧ j≠i)) :
    digits Q x n=digits P x n-2^i := by
  suffices t : digits Q x n+2^i=digits P x n by omega
  induction n with
  | zero => omega
  | succ n ih =>
    rw [digits,digits]
    by_cases e:i=n
    · subst i
      rw [digEq (P:=P) (fun j b=>(r j (by omega)).trans (and_iff_left (by omega))),
        bit0 (show ¬Q (x+n) by rw [r _ (by omega)];simp),bit1 p]
      simp
    have w : bit Q (x+n)=bit P (x+n) := by
      exact equalEntry ((r n (by omega)).trans (and_iff_left (Ne.symm e)))
    rw [w];have :=ih (by omega) (fun j b=>r j (by omega));omega

theorem digMask (r : ∀ j,j<n → (Q (x+j) ↔ P (x+j) ∧ j<i)) :
    digits Q x n=digits P x n%2^i := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    by_cases e:n<i
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (width P x _) (Nat.pow_le_pow_right (by decide) e))]
      apply digEq;intro j l;rw [r _ l,and_iff_left (by omega)]
    rw [digits,digits,bit0 (show ¬Q (x+n) by rw [r _ (by omega)];omega),
      Nat.zero_mul,Nat.add_zero,ih (fun j l=>r j (by omega))]
    obtain ⟨k,h⟩:=Nat.exists_eq_add_of_le (by omega:i≤n)
    rw [show 2^n=2^k*2^i by rw [←Nat.pow_add,Nat.add_comm,←h],←Nat.mul_assoc,Nat.add_mul_mod_self_right]
#print axioms digMask

end
end Interval.Eight.Jet

