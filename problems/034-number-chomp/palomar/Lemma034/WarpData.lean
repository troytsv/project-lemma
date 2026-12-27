module

public import Lemma034.WarpResult

@[expose] public section

namespace Chomp.Loom
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Circuit Garden Table
variable {Z : Chain.Net} {J d i j k a b p q r z x y : Nat}
variable {D : Grid Z} {N : Nat} {u : Cell → Nat} {f : Nat → Nat} {h : Block}
variable {r₁ r₂ : Row} {c v : Cell} {t l m n : Nat}
variable {S : Script D} {F : Lamp} {I O : Int}
open Marks4 Sparse
variable {h' : Block} {ε : Bool}
def frame (Z : Chain.Net) : Grid Z where
  count := Yarn.width Z.n
  on := Yarn.wire Z
  odd := (diagram Z).odd
  gate := (diagram Z).gate
  row := (diagram Z).row
  head := (diagram Z).head
  link := (diagram Z).link
  few := (diagram Z).few

theorem canonical (Z : Chain.Net) : frame Z=diagram Z := rfl

def algorithm (K : Chain.Arena) : Script (frame K.net) :=
  ⟨Twill.numbering _, Bobbin.names _⟩

structure Switches (D : Grid Z) where
  light : Nat → Nat → Bool
  right : ∀ i, i≤Z.n → ∀ t, light i t=true ↔ D.on i t

structure Register (D : Grid Z) where
  blocks : List Block
  cells : List Cell
  hasBlock : ∀ h, h ∈ blocks ↔ D.okay h
  hasCell : ∀ c, c ∈ cells ↔ D.good c

structure Tester (U : Pool) where
  bit : Nat → Bool
  sound : ∀ x, bit x=true ↔ U x

theorem sameOutput (K : Chain.Arena) (m : Nat) :
    (algorithm K).semigroup m=output K m := rfl
end Chomp.Loom
