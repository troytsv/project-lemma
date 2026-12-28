module

public import Init

@[expose] public section

/- Independent physical interface. This file has no dependency on the
   certificate language, the checker or the supplied answers. -/
namespace Question

def ordinary (A : List Nat) : Prop :=
  A.Nodup ∧ ∀ r ∈ A, r < 65536

def size4 (r : Nat) : Prop :=
  r < 65536 ∧ ((List.range 16).filter r.testBit).length = 4

def share (x r : Nat) : Prop :=
  ∃ j : Nat, j < 16 ∧ x.testBit j = true ∧ r.testBit j = true

def legal (A : List Nat) : Prop :=
  ordinary A ∧ (∀ r ∈ A, size4 r) ∧ ∀ r ∈ A, ∀ u ∈ A, share r u

def same (A B : List Nat) : Prop :=
  ∃ g : Nat → Nat, (∀ i, i < 16 → g i < 16) ∧
    (∀ i j, i < 16 → j < 16 → g i = g j → i = j) ∧
    (∀ j, j < 16 → ∃ i, i < 16 ∧ g i = j) ∧
    (∀ r ∈ A, ∃ t ∈ B, ∀ i, i < 16 → r.testBit i = t.testBit (g i)) ∧
    (∀ t ∈ B, ∃ r ∈ A, ∀ i, i < 16 → r.testBit i = t.testBit (g i))

def entry (r u : Nat) :=
  ((List.range 16).filter (fun i => r.testBit i && u.testBit i)).length - 1

open Std Lean.Grind
def transition (inclusive : Bool) (a b : Nat) (base : List Nat)
    (goals : List (List Nat)) : Prop :=
  legal base ∧
  (∀ g ∈ goals, legal g ∧ g.length = base.length + 1) ∧
  ∀ rows, ordinary rows → same rows base → ∀ mask,
    (size4 mask ∧ mask ∉ rows ∧ ∀ r ∈ rows, share mask r) →
    ∀ (V : Type) [NatModule V] [LE V] [IsPreorder V] [OrderedAdd V]
      [LT V] [LawfulOrderLT V] (amount : Nat → V) (unit : V),
      (∀ r ∈ mask :: rows, 0 ≤ amount r) → 0 < unit →
      (∀ r ∈ mask :: rows,
        ((mask :: rows).map (fun u => entry r u • amount u)).sum ≤ (3 : Nat) • unit) →
      (if inclusive then a • unit ≤ b • ((mask :: rows).map amount).sum
       else a • unit < b • ((mask :: rows).map amount).sum) →
      ∃ g ∈ goals, same (mask :: rows) g

end Question
