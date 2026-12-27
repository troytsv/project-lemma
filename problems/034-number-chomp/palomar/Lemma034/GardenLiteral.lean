module

public import Lemma034.GardenGate

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
variable {X M : Pool} {f : Nat → Nat}
theorem beginning (S : Pool) (N : Nat) (A B : Pool) : ¬win S N 0 A B := id

theorem rules (S : Pool) (N k : Nat) (A B : Pool) :
    win S N (k+1) A B ↔
      ∃ i, i<N ∧ A i ∧ num N (fun j => B j ∧ ¬∃ v, S v ∧ j=i+v)%2=1 ∧
      ¬win S N k (fun j => A j ∧ j≠i) (fun j => B j ∧ ¬∃ v, S v ∧ j=i+v) := Iff.rfl

theorem lamp (S U : Pool) (N p : Nat) :
    Aim S U N p ↔ Twin S U N p ∨
    p=0 ∧ (∃ x, Atom S x ∧ ∀ i, U i → above S x i) ∧ num N U%2=0 := Iff.rfl

theorem transfer {T R : Bool → Pool} (n : Net S m N T R) (e : Exposed S m N)
    (d : Deck S (apery S m) W C D X M N f) (z : Gate S (apery S m) X C M N a) :
    ((∃ x, 0<x ∧ S x ∧ ∃ j, ∀ k, j≤k → ¬can S k [x]) ↔ ¬win S N N X C) ∧
    (¬can S N [m] ↔ ¬win S N N X C) := by
  have h := lift n e d z
  exact ⟨h,(n.simplify e (d.bits n.rail.g z) (Nat.le_refl N)).symm.trans h⟩

end Chomp.Garden
