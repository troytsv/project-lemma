module

public import Lemma034.WarpView

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
namespace Script
variable (S : Script D)

abbrev point (h : Block) (s : Bool) := S.raw (.strip h s false)
def extra (y : Nat) (h : Block) :=
  D.okay h ∧ ∃ x, S.E x ∧ x≠S.point h false ∧ S.seed h=x+y

def W : Pool := fun y =>
  (¬S.T y ∧ ∃ x z, S.E x ∧ S.E z ∧ y=x+z) ∨ ∃ h, S.extra y h

abbrev R := bands (scale D) S.E S.W

def spare : Pool := fun y =>
  (¬S.T y ∧ ∃ x z, S.E x ∧ S.E z ∧ y=x+z) ∨
  ∃ h x, D.okay h ∧ S.E x ∧ S.seed h=x+y

abbrev B := Band.shift (48*scale D) S.spare
abbrev lowRow := panes (24*scale D) (D.wing S.atCell)
abbrev lastRow := 24*scale D+S.edge
def missing (h : Block) := S.seed h-S.point h false
def quad (h : Block) : Quad :=
  ⟨24*scale D+S.point h false,24*scale D+S.point h true,
    Repeat.width h.d,48*scale D+S.missing h⟩

theorem edgeCell : S.E S.edge := ⟨.raw last,show 18<19 by decide,rfl⟩
theorem pointCell (o : D.okay h) (s : Bool) : S.E (S.point h s) :=
  ⟨.raw (.strip h s false),o,rfl⟩

theorem rowActive (o : D.okay h) : S.G (S.point h false) :=
  .inl ⟨h.b,h,false,false,o,rfl,rfl⟩

theorem missingVal (o : D.okay h) : S.seed h=S.point h false+S.missing h := by
  have := rowBound (S.pointCell o false)
  have := S.seedBound o
  unfold missing;omega

theorem spareW {S : Script D} (g : S.W y) : S.spare y := by
  rcases g with b|⟨h,o,x,p,_,e⟩
  · exact .inl b
  exact .inr ⟨h,x,o,p,e⟩

theorem missingB (o : D.okay h) : S.B (S.quad h).k :=
  ⟨S.missing h,.inr ⟨h,_,o,S.pointCell o false,S.missingVal o⟩,rfl⟩

theorem wide {S : Script D} (g : S.spare y) :
    94*radix D<y ∧ y<106*radix D ∧ y%2=0 := by
  rcases g with ⟨_,x,z,v,w,rfl⟩|⟨h,x,o,a,t⟩
  · have := rowBound v
    have := rowBound w
    omega
  have := rowBound a
  have := S.seedBound o
  omega

theorem range (S : Script D) : Sparse.Range S.R S.A S.B (scale D) S.lastRow := by
  have := size (D:=D)
  refine ⟨?_,?_,.inl rfl,?_,?_,?_,fun _ a => .inr (.inr (.inr a))⟩
  · unfold scale;omega
  · have := rowBound S.edgeCell
    unfold lastRow scale;omega
  · rintro _ ⟨x,g,rfl⟩
    have := rowBound g
    refine ⟨.inr (.inl ⟨x,g,rfl⟩),?_⟩
    unfold scale;omega
  · rintro _ ⟨x,g,rfl⟩
    have := wide g
    unfold scale;omega
  rintro _ (z|a|⟨x,o,rfl⟩|e) b
  · exact .inl z
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨_,spareW o,rfl⟩)
  omega
end Script
end Chomp.Loom
