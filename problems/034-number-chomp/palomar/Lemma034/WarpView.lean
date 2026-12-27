module

public import Lemma034.WarpDistinct

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
namespace Script

theorem room (S : Script D) : Repeat.room S.A := by
  rintro _ _ ⟨_,⟨c,g,rfl⟩,rfl⟩ ⟨_,⟨v,b,rfl⟩,rfl⟩ lt
  apply Nat.le_of_not_gt
  intro gap
  have := injCell (S:=S) g b (by omega) (by omega)
  subst v
  omega

theorem comp_target (a : D.valid r₁) (b : D.valid r₂) (t : i<D.length)
    (w : j<D.length) (q : S.top i=S.raw r₁+(S.top j-S.raw r₂)) :
    i=j ∧ r₁=r₂ := by
  have l := S.topBound w
  have d := S.rawBound b
  have v := (S.topSpell t (dash i)).near
    ((S.rawSpell a (dash i)).append ((S.topSpell w (dash i)).remove
      (S.rawSpell b (dash i)) (by omega))) (by decide) (by omega) (by omega)
  have id : i=j := by
    apply Classical.byContradiction
    intro ne
    simp [dash,ne] at v
  subst j
  exact ⟨rfl,injRow (S:=S) a b (by omega) (by omega)⟩

theorem hit_entry (a : D.good c) (b : D.good v) (t : i<D.length)
    (q : S.top i=S.atCell c+S.atCell v) : D.entry c i := by
  have g (F : Lamp) := (S.topSpell t F).near
    ((S.cellSpell a F).append (S.cellSpell b F)) (by decide) (by omega) (by omega)
  have r := g degree
  cases c <;> cases v <;> simp only [score,degree] at r <;> try omega
  case raw.comp u w j =>
    rw [atCell,atCell] at q
    obtain ⟨e,d⟩ := comp_target (S:=S) (r₁:=u) (r₂:=w) (j:=j) a b.1 t b.2.1 q
    rw [e,d];exact b.2.2
  case comp.raw u j w =>
    simp only [atCell] at q
    rw [Nat.add_comm] at q
    exact (comp_target (S:=S) (r₁:=w) (r₂:=u) (j:=j) b a.1 t a.2.1 q).1
  case dot.dot j k =>
    have e := g (dash i)
    change i=j
    apply Classical.byContradiction
    intro ne
    by_cases w : i=k
    · subst k;simp [score,dash,ne] at e
    simp [score,dash,ne,w] at e

theorem view (S : Script D) : Readout D (scale D) S.atCell S.top := by
  refine ⟨?_,?_,?_,fun _ _ t y => injTop t y,?_⟩
  · intro c v
    have := S.cellBound v
    unfold scale;omega
  · intro i t
    have := S.topBound t
    unfold scale;omega
  · intro c v g b t
    exact injCell (S:=S) g b (by omega) (by omega)
  intro c i a b
  constructor
  · rintro ⟨_,⟨v,l,rfl⟩,e⟩
    exact hit_entry a l b e
  intro e
  have t := S.topBound b
  cases c with
  | raw r =>
    have := S.rawBound (r₁:=r) a
    refine ⟨_,⟨.comp r i,⟨a,b,e⟩,rfl⟩,?_⟩
    simp only [atCell]
    omega
  | comp r j =>
    change i=j at e
    subst j
    have := S.rawBound (r₁:=r) a.1
    refine ⟨_,⟨.raw r,a.1,rfl⟩,?_⟩
    simp only [atCell]
    omega
  | dot j =>
    change i=j at e
    subst j
    exact ⟨_,⟨.dot i,a,rfl⟩,rfl⟩
end Script
end Chomp.Loom
