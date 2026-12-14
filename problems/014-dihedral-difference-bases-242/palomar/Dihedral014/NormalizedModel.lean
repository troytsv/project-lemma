module

public import Std

@[expose] public section

namespace Normalized014

def reps (d : Fin 9 → Fin 11) : List Nat :=
  [0, 11, 1] ++ (List.finRange 9).map (fun i => (i.val + 2) + 11 * (d i).val)

def Missing (d : Fin 9 → Fin 11) : Prop :=
  ∃ t : Fin 121, t.val % 11 ≠ 0 ∧
    ∀ a ∈ reps d, ∀ b ∈ reps d, (a + 121 - b) % 121 ≠ t.val

end Normalized014
