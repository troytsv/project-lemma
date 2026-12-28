module

public import Lemma040.SLData

@[expose] public section

namespace Capacity16.Pencil7.Branch
set_option autoImplicit false

/-- The triangle edges in certificate order are edge 4, edge 2 and edge 1.
    A selected test in each class need not be the only one present. -/
def takeAt : Nat → Family
  | 0 => {test 0 4, test 1 4, test 2 4, test 3 4}
  | 1 => {test 0 4, test 1 4, test 2 4, test 3 2}
  | 2 => {test 0 4, test 1 4, test 2 2, test 3 2}
  | 3 => {test 0 4, test 1 4, test 2 2, test 3 1}
  | 4 => {test 0 4, test 1 2, test 2 2, test 3 2}
  | 5 => {test 0 4, test 1 2, test 2 2, test 3 1}
  | _ => ∅

/-- An empty class rules out only its three triangle tests. -/
def omitAt : Nat → Family
  | 6 => {test 0 4, test 0 2, test 0 1}
  | 7 => {test 1 4, test 1 2, test 1 1}
  | _ => ∅

def Triangle (B : Family) : Prop :=
  ∃ i : Nat, i < 8 ∧ takeAt i ⊆ B ∧ ∀ X ∈ omitAt i, X ∉ B

end Capacity16.Pencil7.Branch
