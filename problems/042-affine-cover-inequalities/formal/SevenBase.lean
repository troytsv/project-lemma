import UniformCover

/-!
Label the seven nonzero three-bit vectors by their binary values minus one.
A row lists the vectors having dot product one with that label over F₂.
These are the complements of the lines of the Fano plane.
-/
namespace CriticalJoin.Uniform.Seven
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

def row (i : Fin 7) : Finset (Fin 7) :=
  if i = 0 then {0,2,4,6}
  else if i = 1 then {1,2,5,6}
  else if i = 2 then {0,1,4,5}
  else if i = 3 then {3,4,5,6}
  else if i = 4 then {0,2,3,5}
  else if i = 5 then {1,2,3,4}
  else {0,1,3,6}

theorem size : ∀ i : Fin 7, (row i).card = 4 := by decide

theorem symmetric : ∀ i j : Fin 7, i ∈ row j ↔ j ∈ row i := by decide

theorem different : ∀ i j : Fin 7, i = j ∨ ∃ a ∈ row i, a ∉ row j := by decide

theorem distinct : Function.Injective row := by
  intro i j h
  rcases different i j with eq | ⟨a, ha, miss⟩
  · exact eq
  · exact False.elim (miss (h ▸ ha))

theorem missed : ∀ p q : Fin 7, ∃ i : Fin 7, p ∉ row i ∧ q ∉ row i := by decide

theorem three : ∀ i : Fin 7, ∃ p ∈ ({0,1,3} : Finset (Fin 7)), p ∈ row i := by decide

theorem through (p : Fin 7) :
    (univ.filter fun i => p ∈ row i) = row p := by
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact symmetric p i

/-- The lower bound also applies when any label has several representatives. -/
theorem need_three {β : Type*} (label : β → Fin 7) (J : Finset β)
    (hit : ∀ i : Fin 7, ∃ p ∈ J, label p ∈ row i) :
    3 ≤ J.card := by
  classical
  obtain ⟨p, hp, _⟩ := hit 0
  obtain ⟨a, ap, _⟩ := missed (label p) (label p)
  obtain ⟨q, hq, aq⟩ := hit a
  have pq : p ≠ q := fun e => ap (e.symm ▸ aq)
  obtain ⟨b, bp, bq⟩ := missed (label p) (label q)
  obtain ⟨s, hs, bs⟩ := hit b
  have ps : p ≠ s := fun e => bp (e.symm ▸ bs)
  have qs : q ≠ s := fun e => bq (e.symm ▸ bs)
  have sub : ({p,q,s} : Finset β) ⊆ J := by
    exact insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hs))
  have ct : ({p,q,s} : Finset β).card = 3 := by simp [pq, ps, qs]
  exact ct ▸ card_le_card sub

end CriticalJoin.Uniform.Seven
