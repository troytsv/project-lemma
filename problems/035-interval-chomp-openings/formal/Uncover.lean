import Unilateral
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

structure LowBoard (a c r : Nat) (P : Board) : Prop extends Field a c r P where
  max : ∀ z, P z → z<a+r

theorem LowBoard.cutAt (s : LowBoard a c r P) (x) :
    LowBoard a c r (cut a c P x) := ⟨s.toField.stay _,fun _ h => s.max _ h.1⟩

theorem LowBoard.ordinary (s : LowBoard a c r P) :
    Loss a c off P ↔ bot a P%2=0 ∧ low a r P%2=0 := by
  have n : ∀ j, r≤j → ¬T a P j := fun j u t =>
    Nat.not_lt_of_ge (Nat.add_le_add_left u a) (s.max _ t)
  have e : high a r P=0 := pop0 (fun _ k _ => n _ k)
  rw [loss ⟨s.toField,fun _ _ _ j l _ p => False.elim (n j l p)⟩]
  unfold rule even odd; omega

theorem Veil.lowTest (s : Veil a c r m J) (b : LowBoard a c r P) :
    Loss a c J P ↔ bot a P%2=0 ∧ low a r P%2=0 ∧ ¬J P := by
  have u : SingleSide a c r m 0 P :=
    ⟨b.toField,by have := s.coord; omega,fun j _ t => ⟨by omega,by have := b.max (a+j) t; omega⟩⟩
  have e : high a r P=0 := pop0 (fun j d _ t => by have := b.max (a+j) t; omega)
  rw [s.side u,splitB s.toRange,e,Nat.add_zero]
end
end Layers
