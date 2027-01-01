import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

namespace Twenty

abbrev Row := Finset (Fin 20)
abbrev Family := Finset Row

def Packing (C : Family) : Prop :=
  (∀ B ∈ C, B.card = 6) ∧ (∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card ≤ 2)

def Opt (C : Family) : Prop := C.card = 40 ∧ Packing C

def HasOddTest (C : Family) : Prop :=
  ∃ T : Row, T.card % 2 = 1 ∧ ∀ B ∈ C, (B ∩ T).card % 2 = 0

def AllSum (C : Family) : Prop :=
  ∃ F : Family, F ⊆ C ∧ ∀ i : Fin 20, (F.filter (fun B => i ∈ B)).card % 2 = 1

def Relabel (C D : Family) : Prop :=
  ∃ e : Equiv.Perm (Fin 20), ∀ B : Row, B ∈ C ↔ B.image e ∈ D

end Twenty
