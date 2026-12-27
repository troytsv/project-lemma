import CoastPassEarly
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000

variable {f : Nat → Joint} {m : Nat}

/-- Once the odd gap has been passed, all remaining joints are identical. -/
abbrev Tail (s : Nat) := s=101 ∨ s=96 ∨ s=341 ∨ s=1022
abbrev One (s : Nat) := s=83 ∨ s=353 ∨ s=111 ∨ s=99 ∨ s=66 ∨ s=537 ∨ s=112

theorem finish (m : Nat) (h : Tail t) (z : ∀ j, 1≤j → j≤3+2*m → f j=first) :
    inside f right m t=1 := by
  refine constant (v:=first) (w:=first) ?_ ?_ (z 1 (by omega) (by omega))
    fun i l u=>z i (by omega) u
  all_goals rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem oneGap (m : Nat) (l : 3≤i) (e : i%2=1) (u : i≤3+2*m) (h : One t)
    (d : f i=pair) (z : ∀ j, 1≤j → j≤3+2*m → j≠i → f j=first) :
    inside f right m t=1 := by
  induction m generalizing t with
  | zero =>
    obtain rfl : i=3 := by omega
    rw [inside]
    rw [d,z 2 (by omega) (by omega) (by omega),z 1 (by omega) (by omega) (by omega)]
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  | succ m ih =>
    rw [inside,z (3+2*m+1) (by omega) (by omega) (by omega)]
    by_cases v : 3+2*m+2=i
    · rw [v,d]
      apply finish _ _ (fun j b a=>z j b (by omega) (by omega))
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    rw [z _ (by omega) (by omega) v]
    apply ih (by omega) _ (fun j b a=>z j b (by omega))
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms oneGap
end
end Current.Wide.Arch.CoastPass
