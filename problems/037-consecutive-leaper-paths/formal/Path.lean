module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Choose

@[expose] public section

/- Cell and IsPath from Zebra.Path, Project Lemma 025, seven-eight-zebra-paths-v1.0.3.
   The general leaper relation below is independent of the zebra-specific definitions. -/
namespace Zebra

abbrev Cell (h w : ℕ) := Fin h × Fin w

def IsPath {V : Type*} {m : ℕ} (adj : V → V → Prop) (f : Fin m → V) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin m, j.val=i.val+1 → adj (f i) (f j)

end Zebra

namespace Thin

open Zebra

def Gap (x y d : ℕ) : Prop := x + d = y ∨ y + d = x

def Leap (r : ℕ) {h w : ℕ} (u v : Cell h w) : Prop :=
  (Gap u.1.val v.1.val r ∧ Gap u.2.val v.2.val (r+1)) ∨
  (Gap u.1.val v.1.val (r+1) ∧ Gap u.2.val v.2.val r)

def Closes {V : Type*} {m : ℕ} (adj : V → V → Prop) (f : Fin m → V) : Prop :=
  3 ≤ m ∧ ∀ i j : Fin m, i.val + 1 = m → j.val = 0 → adj (f i) (f j)

def OpenAt (r h w m : ℕ) : Prop :=
  ∃ f : Fin m → Cell h w, IsPath (Leap r) f

def ClosedAt (r h w m : ℕ) : Prop :=
  ∃ f : Fin m → Cell h w, IsPath (Leap r) f ∧ Closes (Leap r) f

end Thin
