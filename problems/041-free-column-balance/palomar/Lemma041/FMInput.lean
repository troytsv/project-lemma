module

public import Lemma041.FBSpec
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
Binary tests with an arbitrary condition on the constrained coordinates.
The first summand is genuinely free. A tested pair is required precisely
when its two values extend to a single legal full row.
-/

namespace FreeBalance.Binary
open Finset

variable {F J : Type*} {N M : ℕ}

abbrev Row (F J : Type*) := F ⊕ J → Bool
abbrev Table (N : ℕ) (F J : Type*) := Fin N → Row F J

def Valid (P : (J → Bool) → Prop) (A : Table N F J) : Prop :=
  (∀ r, P (fun j => A r (.inr j))) ∧
  ∀ u v, u ≠ v → ∀ a b,
    (∃ t : Row F J, P (fun j => t (.inr j)) ∧ t u = a ∧ t v = b) →
    ∃ r, A r u = a ∧ A r v = b

/-- A class is indexed by a row exhibiting the desired value.
Absent levels never become obligations, and coincident classes are harmless. -/
def classes (A : Table N F J) (w : Fin N × J) : Finset (Fin N) :=
  univ.filter fun r => A r (.inr w.2) = A w.1 (.inr w.2)

def supports (A : Table N F J) (i : F) : Finset (Fin N) :=
  univ.filter fun r => A r (.inl i) = true

def count (A : Table N F J) (i : F) (a : Bool) : ℕ :=
  (univ.filter fun r => A r (.inl i) = a).card

def Balanced (A : Table N F J) : Prop :=
  ∀ i, count A i false ≤ count A i true + 1 ∧ count A i true ≤ count A i false + 1

/-- Row index zero is common to all free one-sets. -/
def Standard (A : Table N F J) : Prop :=
  ∃ p : Fin N, p.val = 0 ∧ ∀ i, A p (.inl i) = true ∧ count A i true = N / 2

theorem standard_balanced {A : Table N F J} (h : Standard A) : Balanced A := by
  obtain ⟨_, _, h⟩ := h
  intro i
  have sum : count A i true + count A i false = N := by
    simpa [count] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun r => A r (.inl i) = true))
  have := (h i).2
  omega

private theorem side_value (A : Table N F J) (i : F) {X : Finset (Fin N)}
    (h : Side univ (supports A i) X) :
    ∃ a, ∀ r, r ∈ X ↔ A r (.inl i) = a := by
  rcases h with rfl | rfl
  · exact ⟨true, by simp [supports]⟩
  · exact ⟨false, by simp [supports]⟩

theorem prepare {P : (J → Bool) → Prop} {A : Table N F J} (pos : 0 < N) (h : Valid P A) :
    Covered univ (supports A) (classes A) := by
  classical
  refine ⟨fun _ => subset_univ _, fun _ => subset_univ _, ?_, ?_⟩
  · intro i k ne X hx Y hy
    obtain ⟨a, sa⟩ := side_value A i hx
    obtain ⟨b, sb⟩ := side_value A k hy
    let r : Fin N := ⟨0, pos⟩
    let t : Row F J := Sum.elim (fun f => if f = i then a else b) (fun j => A r (.inr j))
    have diff : (Sum.inl i : F ⊕ J) ≠ .inl k := fun e => ne (Sum.inl.inj e)
    obtain ⟨v, va, vb⟩ := h.2 _ _ diff a b
      ⟨t, h.1 r, by simp [t], by simp [t, Ne.symm ne]⟩
    exact ⟨v, (sa v).mpr va, (sb v).mpr vb⟩
  · intro i w X hx
    obtain ⟨a, sa⟩ := side_value A i hx
    let t : Row F J := Sum.elim (fun _ => a) (fun j => A w.1 (.inr j))
    obtain ⟨v, va, vb⟩ := h.2 (.inl i) (.inr w.2) (by simp) a (A w.1 (.inr w.2))
      ⟨t, h.1 w.1, rfl, rfl⟩
    exact ⟨v, (sa v).mpr va, mem_filter.mpr ⟨mem_univ _, vb⟩⟩

end FreeBalance.Binary
