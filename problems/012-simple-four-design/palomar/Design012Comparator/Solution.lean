module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Finset.Powerset
public import Design012.ArbitraryCycle

@[expose] public section

/-- Theorem 1 of Project Lemma 012. Each block occurs at most once.
A permutation moving exactly five points in one cycle cannot preserve the family. -/
theorem Design012Comparator.no_single_five_cycle {X : Type} [Fintype X] [DecidableEq X]
    (size : Fintype.card X = 13) (blocks : Finset (Finset X))
    (uniform : ∀ B ∈ blocks, B.card = 6)
    (index : ∀ Q : Finset X, Q.card = 4 → (blocks.filter (fun B => Q ⊆ B)).card = 6)
    (g : Equiv.Perm X) (cycle : g.IsCycle) (moved : g.support.card = 5) :
    ¬ (∀ B : Finset X, B.map g.toEmbedding ∈ blocks ↔ B ∈ blocks) :=
  Design13.finite_point_exclusion size blocks ⟨uniform, index⟩ g cycle moved
