module

public import Lemma040.C16Price

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false

abbrev Mask := Finset Nat
abbrev Family := Finset Mask

def eight : Family :=
  insert {0,4,7,11} {{0,5,8,10}, {1,3,7,10}, {1,4,8,9}, {1,5,6,11},
    {2,3,8,11}, {2,4,6,10}, {2,5,7,9}}

def ninth : Mask := {0,3,6,9}
def nine : Family := insert ninth eight
def lines (i : Nat) : Mask := {3*i,3*i+1,3*i+2}
def Hit (X : Mask) : Prop := ∀ P ∈ eight, (X ∩ P).Nonempty
def Free (X : Mask) : Prop := ∀ i ∈ range 4, ¬ lines i ⊆ X

/-- Only the core labels. No assumptions on a family or its weights. -/
structure Shape (X : Mask) : Prop where
  lower : 3 ≤ X.card
  triple : X.card = 3 → ∃ i ∈ range 4, X = lines i
  full : X.card = 4 → Free X → (X ∩ ninth).Nonempty → X ∈ nine
  miss : X.card = 4 → Free X → ¬(X ∩ ninth).Nonempty →
    (∑ P ∈ eight, (X ∩ P).card) = 12 ∧ ∃ i ∈ range 4, ¬(X ∩ lines i).Nonempty
  five : X.card = 5 → (X ∩ ninth).Nonempty →
    (∀ i ∈ range 4, (X ∩ lines i).Nonempty) → ∃ P ∈ nine, P ⊆ X

def Geometry : Prop := ∀ X : Mask, X ⊆ range 12 → Hit X → Shape X

end Capacity16.Pencil8
