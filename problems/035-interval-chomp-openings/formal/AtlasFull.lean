import AtlasLimit
import Eight29Done

namespace Interval.Atlas
open JournalSix

theorem finalBoard (x : Nat) : ¬opening 29 8 x :=
  doubleSilence (by unfold Region;omega) (by omega) (by omega) Eight29.cut639
    (Layers.Ray.evenTail (by decide) (by decide) rfl rfl) x

theorem complete : classification := oneLeft.mpr finalBoard

theorem moves (a c : Nat) (p : 0<c) (l : c<a) (w : 4*c≤a+3) :
    (Wins a c .A (S a c) ↔ winner a c) ∧ (Wins a c .B (S a c) ↔ ¬winner a c) ∧
    (menu a c).length=(row a c).2.2 ∧ (menu a c).Nodup ∧
    ∀ x, (opening a c x ↔ Physical.start a c x) ∧ (Physical.start a c x ↔ x∈menu a c) :=
  allMoves complete a c p l w

theorem sharp (c t : Nat) (size : 6≤c) (ev : c%2=0) :
    (Onset.correctFrom c t ↔ 4*c≤t+3) ∧ (Onset.startsAt c t ↔ 4*c≤t+3) :=
  Onset.sharp complete size ev (boundary c size ev) t

theorem conjectured (c : Nat) (pos : 0<c) :
    (∃ bound : Nat, ∀ a : Nat, bound ≤ a →
      (Wins a c .A (S a c) ↔ a % 2 = 1 ∧ c % 2 = 1)) ↔
    c%2=1 ∨ c=2 ∨ c=4 := by
  constructor
  · rintro ⟨b,h⟩
    let a := 2*(b+2*c)
    have := (h a (by unfold a;omega)).symm.trans
      (moves a c pos (by unfold a;omega) (by unfold a;omega)).1
    unfold winner a at this
    omega
  intro h
  refine ⟨4*c,?_⟩
  intro a w
  rw [(moves a c pos (by omega) (by omega)).1]
  unfold winner;omega

theorem resolution : ¬conjecture81 := by
  intro h
  have := (conjectured 8 (by decide)).mp (h 8 (by decide))
  omega

#print axioms finalBoard
#print axioms complete
#print axioms moves
#print axioms sharp
#print axioms conjectured
#print axioms resolution
end Interval.Atlas
