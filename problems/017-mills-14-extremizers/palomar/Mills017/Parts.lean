module

public import Mills017.Profile

@[expose] public section

open Finset L14

namespace Mills017

/-- The two split vertices and four disjoint groups of a sparse extremizer. -/
structure SplitParts (z : EqualityData) where
  core : Fin 2 → Fin 14
  core_injective : Function.Injective core
  group : Fin 4 → Edge
  group_card : ∀ i, (group i).card = 3
  group_disjoint : ∀ i j, i ≠ j → Disjoint (group i) (group j)
  core_not_group : ∀ i j, core i ∉ group j
  cover : ∀ x : Fin 14, (∃ i, core i = x) ∨ ∃ j, x ∈ group j
  outside_eq : group 3 = z.outside
  high_mem : ∀ i : Fin 3, (group i.castSucc ∪ {core 0, core 1}) ∈ z.G
  bad_mem : ∀ i : Fin 2, insert (core i) (group 3) ∈ z.bad
  good_meets : ∀ p ∈ z.good, ∀ i : Fin 4, (p ∩ group i).card = 1

end Mills017
