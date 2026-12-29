module

public import Lemma041.FMIndexed
public import Lemma041.FBUpgrade

@[expose] public section

/-!
The row construction has no assumptions about independence or available
values on the constrained side. Only the free columns must form a finite set.
-/
namespace FreeBalance.Binary
open Finset

/-- Impose the common first row as well as balance. Rows may repeat.
The constrained projections survive, with one extra copy at each chosen index. -/
theorem full_matrix {F J : Type*} [Finite F] {n : ℕ} {P : (J → Bool) → Prop}
    {A : Table n F J} (large : 6 ≤ n) (h : Valid P A) :
    ∃ D : Table (n + (n - 1) / 3) F J,
      Valid P D ∧ Retains A D ∧ Standard D ∧ Balanced D :=
  FreeBalance.Binary.matrix (@FreeBalance.upgrade (Fin n) F (Fin n × J) _ _) large h

/-- A partner witnessing all four patterns forces each count to be at least two. -/
theorem two_each {I : Type*} {n : ℕ} (A : Fin n → I → Bool) (i : I)
    (partner : ∃ j, i ≠ j ∧ ∀ a b, ∃ r, A r i = a ∧ A r j = b) (a : Bool) :
    2 ≤ (univ.filter fun r => A r i = a).card := by
  obtain ⟨j, _, both⟩ := partner
  obtain ⟨x, hx, bx⟩ := both a false
  obtain ⟨y, hy, by'⟩ := both a true
  by_contra! bad
  have eq : x = y := card_le_one.mp (by omega :
    (univ.filter fun r => A r i = a).card ≤ 1) x (mem_filter.mpr ⟨mem_univ _, hx⟩)
    y (mem_filter.mpr ⟨mem_univ _, hy⟩)
  subst y
  rw [bx] at by'
  contradiction

/-- Up to five rows, free columns with a partner need no balancing.
The partner can be different for different columns. -/
theorem small_balanced {F J : Type*} {n : ℕ} (A : Table n F J)
    (small : n ≤ 5)
    (partners : ∀ i : F, ∃ j : F ⊕ J, Sum.inl i ≠ j ∧
      ∀ a b, ∃ r, A r (.inl i) = a ∧ A r j = b) : Balanced A := by
  intro i
  have lo : 2 ≤ count A i false := two_each A _ (partners i) false
  have hi : 2 ≤ count A i true := two_each A _ (partners i) true
  have sum : count A i true + count A i false = n := by
    simpa [count] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun r => A r (.inl i) = true))
  omega

end FreeBalance.Binary
