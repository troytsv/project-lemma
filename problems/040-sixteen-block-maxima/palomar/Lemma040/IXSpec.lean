module

public import Lemma040.LJForms
public import Lemma040.PTSpec

@[expose] public section

namespace Capacity16.IntegerExit
set_option autoImplicit false

/-- Case 1 only needs inclusion of the eight rows. -/
def Eight : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat},
    Weighted k v A w → 0 < k → 41*k ≤ 12*v →
    Heavy16.Certificate.pencils8 ⊆ Weighted.fours A →
    5*v ≤ 15*k + 12*((4*k-v)/3)

/-- Same physical inputs as Pencil7.ready, with a triangle in row zero. -/
def Prepare : Prop :=
  ∀ {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat},
    Weighted k v A w → (∀ S ∈ A, 4 ≤ S.card) → Weighted.fours A = Pencil7.pencils7 →
    ∃ (r : Nat) (B : Finset (Finset Nat)) (u : Finset Nat → Nat),
      Pencil7.Normal k v r B u ∧ (r = 0 → Pencil7.Branch.Triangle B)

end Capacity16.IntegerExit
