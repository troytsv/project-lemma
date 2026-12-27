import HTraps
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def tipZone (a m i : Nat) (x : Nat) := 2*a-m+i≤x ∧ x<2*a+i
abbrev ZRow (a c d m) := Front a c (line a d m) 0

structure Dome (a c d m i z : Nat) (P : Board) : Prop where
  row : ZRow a c d m P
  valid : i<m
  first : ∀ j, j<i → P j
  none : ¬P i
  slots : wind a m i z P
  roof : ∀ x, P x → x<a+i ∨ tipZone a m i x

theorem dome (g : FieldG a c r d m s) (f : Crown a c d m P) (h : i<m)
    (z0 : z≤1) (v : P a ↔ z=0) : Dome a c d m i z (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨f.row.cutAt (Nat.zero_le _),h,fun j l=>(before l).mpr (f.full _ (by omega)),
    fun t=>t.2 (.inl rfl),windCut g f h z0 v,?_⟩
  intro y t; have := t.2; unfold D at this; unfold tipZone; omega

theorem Dome.stay (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (h : m<x) (n : x<a ∨ a+m<x) : Dome a c d m i z (cut a c P x) :=
  ⟨f.row.cutAt (Nat.zero_le _),f.valid,
   fun j l=>(before (by have := f.valid; omega)).mpr (f.first _ l),
   fun t=>f.none t.1,f.slots.same g h n,fun y t=>f.roof _ t.1⟩

theorem Dome.smaller (g : FieldG a c r d m s) (f : Dome a c d m i z P) (h : j<m) :
    Dome a c d m (min i j) z (cut a c P j) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨f.row.cutAt (Nat.zero_le _),by omega,
    fun y l=>(before (by omega)).mpr (f.first y (by omega)),?_,f.slots.shrink g h,?_⟩
  · intro p
    by_cases e : i≤j
    · rw [show min i j=i by omega] at p; exact f.none p.1
    rw [show min i j=j by omega] at p; exact p.2 (.inl rfl)
  intro x p
  have := f.roof x p.1; have := f.valid; have := p.2
  unfold tipZone D at *; omega

theorem Dome.size (_g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (x) (h : P x) : x<2*a+m := by
  have := f.valid; have := f.roof x h
  unfold tipZone at *; omega

theorem Dome.places (f : Dome a c d m i z P) (p : P x) :
    x<m ∨ ring d m x ∨ x=a-1 ∨ a≤x ∧ x<a+i ∨ tipZone a m i x := by
  have := f.row.1 x p; have := f.roof x p
  unfold line ring tipZone at *; omega

theorem rowsForce (g : FieldG a c r d m s) (h : i<m) (u : ring d m y) (v : tipZone a m i x) :
    D a c y x := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  unfold ring at u; unfold tipZone at v; unfold D; omega

theorem Dome.forceR (g : FieldG a c r d m s) (f : Dome a c d m i z P)
    (p : P x) (l : 2*a-m≤x) (h : ring d m y) : P y := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have := f.valid
  exact f.row.2.2 _ p _ (.inr (.inl h)) (rowsForce g f.valid h
    ((f.roof x p).resolve_left (by omega)))

end
end EvenH
