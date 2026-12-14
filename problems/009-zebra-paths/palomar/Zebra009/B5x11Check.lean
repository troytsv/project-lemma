module

public import Zebra009.B5x11
public import Zebra009.BoardBound

@[expose] public section

namespace Zebra.B5x11
open Finset
open scoped BigOperators

set_option maxRecDepth 100000

private theorem weights0 : capacity (augmented Move) y0 z0 s0 = 24 ∧
    (∑ x, y0 x) = 6 ∧ (∑ k, (z0 k : ℤ)) = 1 := by decide +kernel
private theorem cuts0 : CutCheck s0 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,5), (2,2), by decide, by decide +kernel, by decide +kernel⟩
private def fullCert : CapacityCert (univ : Finset C) :=
  makeFull y0 z0 s0 cuts0 (by rw [weights0.1,weights0.2.1,weights0.2.2]; decide)

theorem excluded : ¬ HasZebraPath 5 11 55 :=
  no_full_path 5 11 (by decide) fullCert

end Zebra.B5x11
