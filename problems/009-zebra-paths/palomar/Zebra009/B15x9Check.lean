module

public import Zebra009.B15x9
public import Zebra009.BoardBound

@[expose] public section

namespace Zebra.B15x9
open Finset
open scoped BigOperators

set_option maxRecDepth 100000

private def which (u : C) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[index (some u)]?.getD 0

private theorem weights0 : capacity (augmented Move) y0 z0 s0 = 112 ∧
    (∑ x, y0 x) = 28 ∧ (∑ k, (z0 k : ℤ)) = 2 := by decide +kernel
private theorem cuts0 : CutCheck s0 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,4), (2,1), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (6,1), (6,7), by decide, by decide +kernel, by decide +kernel⟩
private theorem holeMargin0 : ∀ a : C, which a=0 →
    112 - 2*rowcap (augmented Move) y0 z0 s0 (some a) <
    2*(2*(28-y0 (some a))+2*2) := by decide +kernel
private def holeCert0 (a : C) (ha : which a=0) : CapacityCert (univ.erase a) :=
  makeHole a y0 z0 s0 cuts0 (by
    rw [(weights0).1,(weights0).2.1,(weights0).2.2]
    exact holeMargin0 a ha)

private def holeCert (a : C) : CapacityCert (univ.erase a) := by
  have hb : which a < 1 := (by decide +kernel : ∀ a : C, which a < 1) a
  exact holeCert0 a (by omega)

theorem excluded : ¬ HasZebraPath 15 9 134 :=
  no_one_short_path 15 9 (by decide) holeCert

end Zebra.B15x9
