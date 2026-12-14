module

public import Bala021.Physical

@[expose] public section

namespace StrictRows
open BalaPilot Finset
abbrev R := ZMod 79

private def run : ℕ → R × R × R
  | 0 => (0,1,1)
  | n+1 =>
    let (y,x,w) := run n
    ((x-1)*y+w,x*39,58*x*w)

private theorem state (n : ℕ) :
    run n = (row 39 58 n, (39:R)^n, weight 39 58 n) := by
  induction n with
  | zero => simp [run,row,weight]
  | succ n ih => rw [run,ih, step,wstep,pow_succ]

set_option maxHeartbeats 800000 in
theorem sharp :
    IsUnit (39:R) ∧ IsUnit (58:R) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 4 → row (39:R) 58 (n+109) = row 39 58 n) ∧
    row (39:R) 58 (5+109) ≠ row 39 58 5 := by
  have inv : (39:R)*77=1 ∧ (58:R)*15=1 := by decide
  refine ⟨⟨⟨39,77,inv.1,by decide⟩,rfl⟩,⟨⟨58,15,inv.2,by decide⟩,rfl⟩,?_,?_⟩
  · intro n lo hi
    have eq : (run (n+109)).1=(run n).1 := by
      rcases show n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega with rfl|rfl|rfl|rfl <;> decide +kernel
    simpa only [state] using eq
  · have ne : (run (5+109)).1≠(run 5).1 := by decide +kernel
    simpa only [state] using ne

end StrictRows
