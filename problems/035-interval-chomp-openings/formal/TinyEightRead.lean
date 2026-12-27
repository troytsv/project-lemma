import TinyEightHeadEnd

namespace Interval.Eight.Cube.Head
variable {a m d : Nat} {P : Board}

abbrev good (d m : Nat) : Prop :=
  (if d=0 then p2 else p3).testBit m = true

theorem read (lo:31≤a) (roof:Roof a P) (many:2≤pop P 6 (a-15))
    (eq:pop P 6 (a-7)%2=d) (s:m<2^19)
    (bits:∀ i,i<19→(m.testBit i ↔ P (cell a i))) (ok:good d m) :
    Loss a 8 (Interval.Eight.Head.trigger a) P := by
  apply (terminal lo roof ⟨s,bits⟩).mpr
  rw [Rim.popAdd P (show 6≤a-15 by omega) (show a-15≤a-7 by omega)] at eq
  unfold accepts ledger west east
  rw [ite_eq_right (by omega),ite_eq_right (by omega),eq]
  exact ok

end Interval.Eight.Cube.Head
