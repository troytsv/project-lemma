module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-! Binary constrained pair coverage on a finite simple graph.
Each edge labels one binary column. The additional column is indexed by none. -/

namespace TestGraph
open Finset

variable {V E I : Type*}

def Adj (P : E → Finset V) (x y : V) : Prop :=
  ∃ e, x ∈ P e ∧ y ∈ P e

structure Good [Fintype V] (P : E → Finset V) : Prop where
  many : 5 ≤ Fintype.card V
  two : ∀ e, (P e).card = 2
  inj : Function.Injective P
  degree : ∀ x : V, ∃ e f, e ≠ f ∧ x ∈ P e ∧ x ∈ P f
  noTri : ∀ x y z : V, x ≠ y → y ≠ z → z ≠ x →
    Adj P x y → Adj P y z → Adj P z x → False

abbrev Row (E : Type*) := Option E → Bool

def Legal (P : E → Finset V) (r : Row E) : Prop :=
  ∀ e f, e ≠ f → r (some e) = true → r (some f) = true →
    ∃ v, v ∈ P e ∧ v ∈ P f

def Extendible (P : E → Finset V) (i j : Option E) (a b : Bool) : Prop :=
  ∃ r : Row E, Legal P r ∧ r i = a ∧ r j = b

def Forbidden (P : E → Finset V) (i j : Option E) (a b : Bool) : Prop :=
  match i, j with
  | some e, some f => a = true ∧ b = true ∧ Disjoint (P e) (P f)
  | _, _ => False

def Free (P : E → Finset V) (i : Option E) : Prop :=
  ∀ j : Option E, i ≠ j → ∀ a b, Extendible P i j a b

def Reduced (P : E → Finset V) : Prop :=
  (∀ i a, ∃ r : Row E, Legal P r ∧ r i = a) ∧
  (∀ i j, i ≠ j → ∀ a b c d, ¬ Extendible P i j a b →
    ¬ Extendible P i j c d → a = c ∧ b = d)

def Valid (P : E → Finset V) (A : I → Row E) : Prop :=
  (∀ r, Legal P (A r)) ∧
  ∀ i j, i ≠ j → ∀ a b, Extendible P i j a b → ∃ r, A r i = a ∧ A r j = b

def Within (s t : ℕ) : Prop := s ≤ t + 1 ∧ t ≤ s + 1

def countU [Fintype I] (A : I → Row E) (a : Bool) : ℕ :=
  (univ.filter fun r => A r none = a).card

def Balanced [Fintype I] (A : I → Row E) : Prop :=
  Within (countU A false) (countU A true)

def Proper (P : E → Finset V) (D : Finset V) (c : V → Bool) : Prop :=
  ∀ e x y, x ∈ P e → y ∈ P e → x ≠ y → x ∉ D → y ∉ D → c x ≠ c y

def classSize [Fintype V] [DecidableEq V] (D : Finset V) (c : V → Bool) (a : Bool) : ℕ :=
  (univ.filter fun v => v ∉ D ∧ c v = a).card

def EvenClasses [Fintype V] [DecidableEq V] (D : Finset V) (c : V → Bool) : Prop :=
  Within (classSize D c false) (classSize D c true)

def star [DecidableEq V] (P : E → Finset V) (x : V) (u : Bool) : Row E
  | none => u
  | some e => decide (x ∈ P e)

/-- Exactly one row per vertex, with an extra row at every deleted vertex. -/
def build [DecidableEq V] (P : E → Finset V) (D : Finset V) (c : V → Bool) :
    V ⊕ ↥D → Row E
  | .inl x => star P x (if x ∈ D then false else c x)
  | .inr x => star P x.val true

end TestGraph
