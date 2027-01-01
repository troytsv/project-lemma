import TwentyCap

namespace Twenty

open Finset

abbrev degAt (C : Family) (x : Fin 20) := (through C x).card
abbrev coDeg (C : Family) (x y : Fin 20) := (through (through C x) y).card
def highs (C : Family) (x : Fin 20) : Row := (other x).filter (fun y => coDeg C x y = 4)
def groupAt (C : Family) (x : Fin 20) : Row := insert x (highs C x)
def fullPts (C : Family) : Row := univ.filter (fun x => degAt C x = 12)
def lows (C : Family) : Row := univ.filter (fun x => degAt C x = 11)

theorem high_mem {C : Family} {x y : Fin 20} :
    y ∈ highs C x ↔ y ≠ x ∧ coDeg C x y = 4 := by
  simp only [highs, mem_filter, other, mem_erase, mem_univ, and_true]

theorem full_mem {C : Family} {x : Fin 20} : x ∈ fullPts C ↔ degAt C x = 12 := by
  simp only [fullPts, mem_filter, mem_univ, true_and]

theorem low_mem {C : Family} {x : Fin 20} : x ∈ lows C ↔ degAt C x = 11 := by
  simp only [lows, mem_filter, mem_univ, true_and]

theorem co_symm (C : Family) (x y : Fin 20) : coDeg C x y = coDeg C y x := by
  unfold coDeg
  congr 1
  ext A
  simp only [mem_through, and_left_comm, and_comm]

theorem high_symm {C : Family} {x y : Fin 20} : y ∈ highs C x ↔ x ∈ highs C y := by
  rw [high_mem, high_mem, co_symm C x y, ne_comm]

/-- Conclusions of degree counting at thirty-nine. -/
structure Near (C : Family) : Prop where
  legal : Packing C
  rows : C.card = 39
  spread : ∀ x, degAt C x = 11 ∨ degAt C x = 12
  six : (lows C).card = 6
  fourteen : (fullPts C).card = 14

/-- Conditions at a full point. -/
structure Star (C : Family) (x : Fin 20) : Prop where
  three : (highs C x).card = 3
  outside : ∀ z, z ∉ groupAt C x → coDeg C x z = 3
  one : ∀ B ∈ through C x, (highs C x ∩ B).card = 1

/-- A four-set of full points recognized without imposing any column choices. -/
structure Quartet (C : Family) (S : Row) : Prop where
  size : S.card = 4
  full : S ⊆ fullPts C
  same : ∀ x ∈ S, groupAt C x = S

theorem group_size {C : Family} {x : Fin 20} (h : Star C x) :
    (groupAt C x).card = 4 := by
  have no : x ∉ highs C x := fun hx => (high_mem.mp hx).1 rfl
  rw [groupAt, card_insert_of_notMem no, h.three]

end Twenty
