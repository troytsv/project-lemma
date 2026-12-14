module

public import Chomp026.PhaseFacts
public import Chomp026.Narrow

@[expose] public section

namespace Six

/-- The 41-column template reads 28 twos, five threes, zero and seven ones. -/
def openingBlock (B : Matrix) (j n s : Nat) : Nat :=
  match n with
  | 0 => s
  | t+1 => step B (j+t) (openingBlock B j t s) (cap 41 33 (j+t))

def Approves (B : Matrix) : Prop :=
  openingBlock B 0 15 1 = 171 ∧
  openingBlock B 15 2 171 = 171 ∧
  openingBlock B 17 24 171 = 1

instance (B : Matrix) : Decidable (Approves B) := by
  unfold Approves
  infer_instance

theorem stage_cap {a i : Nat} (ha : 39 ≤ a) (hi : i < a) :
    cap a (a-8) i = cap 41 33 (stage a i) := by
  by_cases b : i+24 < a
  · have small : stage a i ≤ 16 := by
      unfold stage
      (repeat' split) <;> omega
    unfold cap
    (repeat' split) <;> omega
  · rw [stage_tail ha (by omega)]
    unfold cap
    (repeat' split) <;> omega

private def opened (B : Matrix) (a n : Nat) :=
  eval (dfa B a) 10 (fun i => 10 + cap a (a-8) i) n 1

private theorem readBlock {a : Nat} (ha : 39 ≤ a) (B : Matrix) (i j n : Nat)
    (bound : i+n ≤ a) (align : ∀ l, l < n → stage a (i+l) = j+l) :
    opened B a (i+n) = openingBlock B j n (opened B a i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (by omega) (fun l hl => align l (by omega))
    have shift := align n (by omega)
    unfold opened at *
    rw [show i+(n+1)=i+n+1 by omega, eval,openingBlock,prev]
    dsimp only [dfa]
    rw [Nat.add_sub_cancel_left,stage_cap ha (by omega),shift]

theorem opening_accept {B : Matrix} {a : Nat} (ha : 39 ≤ a) (ho : a % 2 = 1)
    (ok : Approves B) :
    eval (dfa B a) 10 (fun i => 10 + cap a (a-8) i) a 1 = 1 := by
  rcases ok with ⟨head,pair,tail⟩
  have start : opened B a 15 = 171 := by
    have c := readBlock ha B 0 0 15 (by omega) (fun l hl => stage_head a (by omega))
    exact c.trans head
  have repeatable : ∀ n, 15+2*n+24 ≤ a → opened B a (15+2*n) = 171 := by
    intro n
    induction n with
    | zero =>
      intro _
      exact start
    | succ n ih =>
      intro hn
      rw [show 15+2*(n+1) = 15+2*n+2 by omega,readBlock ha B (15+2*n) 15 2 (by omega) ?_,
          ih (by omega),pair]
      intro l hl
      rw [stage_middle (by omega) (by omega)]
      omega
  have before : opened B a (a-24) = 171 := by
    rw [show a-24 = 15+2*((a-39)/2) by omega]
    exact repeatable _ (by omega)
  have last := readBlock ha B (a-24) 17 24 (by omega) (by
    intro l hl
    rw [stage_tail ha (by omega)]
    omega)
  rw [show a-24+24 = a by omega,before,tail] at last
  exact last

#print axioms stage_cap
#print axioms opening_accept
end Six
