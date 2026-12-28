module

public import Lemma040.GLNoView
public import Lemma040.GLMargins
public import Lemma040.C16Group

@[expose] public section

namespace Capacity16.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400

variable {k v : Nat} {A : Finset (Finset Nat)} {w : Finset Nat → Nat}

/-- Equality cannot have a positive residue. -/
theorem equality (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = grid7) (eq : 4*v = 13*k + 4*((4*k-v)/3)) :
    ∃ s : Nat, k = 16*s ∧ v = 55*s := by
  have d := tight h k3 large g eq
  apply d.multiple eq
  by_contra ne
  exact impossible (d.margins eq (Nat.pos_of_ne_zero ne))

/-- Integer grid bound and its equality restriction on the entire positive support. -/
theorem grid (h : Weighted k v A w) (k3 : 3 ≤ k) (large : 41*k ≤ 12*v)
    (g : Weighted.fours A = grid7) :
    4*v ≤ 13*k + 4*((4*k-v)/3) ∧
    (4*v = 13*k + 4*((4*k-v)/3) → ∃ s : Nat, k = 16*s ∧ v = 55*s) :=
  ⟨bound h k3 large g, equality h k3 large g⟩

/-- The same restriction applied directly to the original sixteen indexed blocks. -/
theorem physical {k v : Nat} {B : Board v} (h : Cover k B) (k3 : 3 ≤ k)
    (large : 41*k ≤ 12*v) (g : Weighted.fours (Points.family B) = grid7) :
    4*v ≤ 13*k + 4*((4*k-v)/3) ∧
    (4*v = 13*k + 4*((4*k-v)/3) → ∃ s : Nat, k = 16*s ∧ v = 55*s) :=
  grid (Points.group h (by omega)) k3 large g

theorem exclude24 (h : Weighted 24 82 A w) (g : Weighted.fours A = grid7) : False := by
  obtain ⟨s,ks,_⟩ := equality h (by decide) (by decide) g (by decide)
  omega

theorem exclude40 (h : Weighted 40 137 A w) (g : Weighted.fours A = grid7) : False := by
  obtain ⟨s,ks,_⟩ := equality h (by decide) (by decide) g (by decide)
  omega

theorem board24 {B : Board 82} (h : Cover 24 B) (g : Weighted.fours (Points.family B) = grid7) :
    False := exclude24 (Points.group h (by decide)) g

theorem board40 {B : Board 137} (h : Cover 40 B) (g : Weighted.fours (Points.family B) = grid7) :
    False := exclude40 (Points.group h (by decide)) g

end Capacity16.Grid
