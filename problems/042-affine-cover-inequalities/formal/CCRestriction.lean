import CCPeople

/- Labels live in α, people in ι. Keep one incidence map for every restriction. -/
namespace CriticalJoin.Restrict
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable (I : Finset ι) (F : ι → Finset α)

/-- Active people with their original identities. -/
abbrev active (W : Finset α) : Finset ι := participants I F W

/-- The number of distinct IDs needed to hit W, provided W is covered. -/
noncomputable def rank (W : Finset α) : ℕ := (I.image F).coveringNum W

def Covered (W : Finset α) : Prop := ∀ x ∈ W, ∃ i ∈ I, x ∈ F i

def Separated (C D : Finset α) : Prop := Disjoint (active I F C) (active I F D)

/-- A nonempty side. It may exhaust W. -/
def Side (W C : Finset α) : Prop := C ⊆ W ∧ C.Nonempty ∧ Separated I F C (W \ C)

def Unsplit (W : Finset α) : Prop := ∀ C, Side I F W C → C = W

def Critical (W : Finset α) : Prop :=
  ∀ x ∈ W, rank I F (W.erase x) + 1 = rank I F W

def Contact (C : Finset α) (x : α) : Prop := ∃ i ∈ active I F C, x ∈ F i

end CriticalJoin.Restrict
