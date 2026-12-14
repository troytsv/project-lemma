module

public import Zebra009.B5x13
public import Zebra009.BoardBound

@[expose] public section

namespace Zebra.B5x13
open Finset
open scoped BigOperators

set_option maxRecDepth 100000

private def which (u : C) : ℕ :=
  (#[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 5, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 7, 0, 8, 0, 0, 0, 1, 0, 1, 0, 0, 0, 9, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1] : Array ℕ)[index (some u)]?.getD 0

private theorem weights0 : capacity (augmented Move) y0 z0 s0 = 32 ∧
    (∑ x, y0 x) = 8 ∧ (∑ k, (z0 k : ℤ)) = 1 := by decide +kernel
private theorem cuts0 : CutCheck s0 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,4), (0,8), by decide, by decide +kernel, by decide +kernel⟩
private theorem holeMargin0 : ∀ a : C, which a=0 →
    32 - 2*rowcap (augmented Move) y0 z0 s0 (some a) <
    2*(2*(8-y0 (some a))+2*1) := by decide +kernel
private def holeCert0 (a : C) (ha : which a=0) : CapacityCert (univ.erase a) :=
  makeHole a y0 z0 s0 cuts0 (by
    rw [(weights0).1,(weights0).2.1,(weights0).2.2]
    exact holeMargin0 a ha)

private theorem weights1 : capacity (augmented Move) y1 z1 s1 = 20 ∧
    (∑ x, y1 x) = 5 ∧ (∑ k, (z1 k : ℤ)) = 0 := by decide +kernel
private theorem cuts1 : CutCheck s1 := by
  intro k
  fin_cases k
private theorem holeMargin1 : ∀ a : C, which a=1 →
    20 - 2*rowcap (augmented Move) y1 z1 s1 (some a) <
    2*(2*(5-y1 (some a))+2*0) := by decide +kernel
private def holeCert1 (a : C) (ha : which a=1) : CapacityCert (univ.erase a) :=
  makeHole a y1 z1 s1 cuts1 (by
    rw [(weights1).1,(weights1).2.1,(weights1).2.2]
    exact holeMargin1 a ha)

private theorem weights2 : capacity (augmented Move) y2 z2 s2 = 24 ∧
    (∑ x, y2 x) = 6 ∧ (∑ k, (z2 k : ℤ)) = 0 := by decide +kernel
private theorem cuts2 : CutCheck s2 := by
  intro k
  fin_cases k
private theorem holeMargin2 : ∀ a : C, which a=2 →
    24 - 2*rowcap (augmented Move) y2 z2 s2 (some a) <
    2*(2*(6-y2 (some a))+2*0) := by decide +kernel
private def holeCert2 (a : C) (ha : which a=2) : CapacityCert (univ.erase a) :=
  makeHole a y2 z2 s2 cuts2 (by
    rw [(weights2).1,(weights2).2.1,(weights2).2.2]
    exact holeMargin2 a ha)

private theorem weights3 : capacity (augmented Move) y3 z3 s3 = 60 ∧
    (∑ x, y3 x) = 14 ∧ (∑ k, (z3 k : ℤ)) = 1 := by decide +kernel
private theorem cuts3 : CutCheck s3 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,0), (0,7), by decide, by decide +kernel, by decide +kernel⟩
private theorem holeMargin3 : ∀ a : C, which a=3 →
    60 - 2*rowcap (augmented Move) y3 z3 s3 (some a) <
    2*(2*(14-y3 (some a))+2*1) := by decide +kernel
private def holeCert3 (a : C) (ha : which a=3) : CapacityCert (univ.erase a) :=
  makeHole a y3 z3 s3 cuts3 (by
    rw [(weights3).1,(weights3).2.1,(weights3).2.2]
    exact holeMargin3 a ha)

private theorem weights4 : capacity (augmented Move) y4 z4 s4 = 60 ∧
    (∑ x, y4 x) = 14 ∧ (∑ k, (z4 k : ℤ)) = 1 := by decide +kernel
private theorem cuts4 : CutCheck s4 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,5), (0,12), by decide, by decide +kernel, by decide +kernel⟩
private theorem holeMargin4 : ∀ a : C, which a=4 →
    60 - 2*rowcap (augmented Move) y4 z4 s4 (some a) <
    2*(2*(14-y4 (some a))+2*1) := by decide +kernel
private def holeCert4 (a : C) (ha : which a=4) : CapacityCert (univ.erase a) :=
  makeHole a y4 z4 s4 cuts4 (by
    rw [(weights4).1,(weights4).2.1,(weights4).2.2]
    exact holeMargin4 a ha)

private theorem weights5 : capacity (augmented Move) y5 z5 s5 = 32 ∧
    (∑ x, y5 x) = 5 ∧ (∑ k, (z5 k : ℤ)) = 4 := by decide +kernel
private theorem cuts5 : CutCheck s5 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,5), (0,12), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (0,10), (0,11), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (0,1), (0,2), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (0,0), (0,7), by decide, by decide +kernel, by decide +kernel⟩
private theorem holeMargin5 : ∀ a : C, which a=5 →
    32 - 2*rowcap (augmented Move) y5 z5 s5 (some a) <
    2*(2*(5-y5 (some a))+2*4) := by decide +kernel
private def holeCert5 (a : C) (ha : which a=5) : CapacityCert (univ.erase a) :=
  makeHole a y5 z5 s5 cuts5 (by
    rw [(weights5).1,(weights5).2.1,(weights5).2.2]
    exact holeMargin5 a ha)

private theorem weights6 : capacity (augmented Move) y6 z6 s6 = 32 ∧
    (∑ x, y6 x) = 5 ∧ (∑ k, (z6 k : ℤ)) = 4 := by decide +kernel
private theorem cuts6 : CutCheck s6 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,5), (0,12), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (0,10), (0,11), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (0,1), (0,2), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (0,0), (0,7), by decide, by decide +kernel, by decide +kernel⟩
private theorem holeMargin6 : ∀ a : C, which a=6 →
    32 - 2*rowcap (augmented Move) y6 z6 s6 (some a) <
    2*(2*(5-y6 (some a))+2*4) := by decide +kernel
private def holeCert6 (a : C) (ha : which a=6) : CapacityCert (univ.erase a) :=
  makeHole a y6 z6 s6 cuts6 (by
    rw [(weights6).1,(weights6).2.1,(weights6).2.2]
    exact holeMargin6 a ha)

private theorem weights7 : capacity (augmented Move) y7 z7 s7 = 32 ∧
    (∑ x, y7 x) = 5 ∧ (∑ k, (z7 k : ℤ)) = 4 := by decide +kernel
private theorem cuts7 : CutCheck s7 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,5), (0,12), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (0,10), (0,11), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (0,1), (0,2), by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, (0,0), (0,7), by decide, by decide +kernel, by decide +kernel⟩
private theorem holeMargin7 : ∀ a : C, which a=7 →
    32 - 2*rowcap (augmented Move) y7 z7 s7 (some a) <
    2*(2*(5-y7 (some a))+2*4) := by decide +kernel
private def holeCert7 (a : C) (ha : which a=7) : CapacityCert (univ.erase a) :=
  makeHole a y7 z7 s7 cuts7 (by
    rw [(weights7).1,(weights7).2.1,(weights7).2.2]
    exact holeMargin7 a ha)

private theorem weights8 : capacity (augmented Move) y8 z8 s8 = 36 ∧
    (∑ x, y8 x) = 8 ∧ (∑ k, (z8 k : ℤ)) = 1 := by decide +kernel
private theorem cuts8 : CutCheck s8 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,0), (0,7), by decide, by decide +kernel, by decide +kernel⟩
private theorem holeMargin8 : ∀ a : C, which a=8 →
    36 - 2*rowcap (augmented Move) y8 z8 s8 (some a) <
    2*(2*(8-y8 (some a))+2*1) := by decide +kernel
private def holeCert8 (a : C) (ha : which a=8) : CapacityCert (univ.erase a) :=
  makeHole a y8 z8 s8 cuts8 (by
    rw [(weights8).1,(weights8).2.1,(weights8).2.2]
    exact holeMargin8 a ha)

private theorem weights9 : capacity (augmented Move) y9 z9 s9 = 52 ∧
    (∑ x, y9 x) = 12 ∧ (∑ k, (z9 k : ℤ)) = 1 := by decide +kernel
private theorem cuts9 : CutCheck s9 := by
  intro k
  fin_cases k
  · exact ⟨by decide +kernel, (0,5), (0,12), by decide, by decide +kernel, by decide +kernel⟩
private theorem holeMargin9 : ∀ a : C, which a=9 →
    52 - 2*rowcap (augmented Move) y9 z9 s9 (some a) <
    2*(2*(12-y9 (some a))+2*1) := by decide +kernel
private def holeCert9 (a : C) (ha : which a=9) : CapacityCert (univ.erase a) :=
  makeHole a y9 z9 s9 cuts9 (by
    rw [(weights9).1,(weights9).2.1,(weights9).2.2]
    exact holeMargin9 a ha)

private def holeCert (a : C) : CapacityCert (univ.erase a) := by
  have hb : which a < 10 := (by decide +kernel : ∀ a : C, which a < 10) a
  by_cases h0 : which a=0
  · exact holeCert0 a h0
  by_cases h1 : which a=1
  · exact holeCert1 a h1
  by_cases h2 : which a=2
  · exact holeCert2 a h2
  by_cases h3 : which a=3
  · exact holeCert3 a h3
  by_cases h4 : which a=4
  · exact holeCert4 a h4
  by_cases h5 : which a=5
  · exact holeCert5 a h5
  by_cases h6 : which a=6
  · exact holeCert6 a h6
  by_cases h7 : which a=7
  · exact holeCert7 a h7
  by_cases h8 : which a=8
  · exact holeCert8 a h8
  exact holeCert9 a (by omega)

theorem excluded : ¬ HasZebraPath 5 13 64 :=
  no_one_short_path 5 13 (by decide) holeCert

end Zebra.B5x13
