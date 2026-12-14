module

public import Zebra009.Endpoint

@[expose] public section

namespace Zebra.B5x12
open Finset

abbrev C := Cell 5 12
abbrev V := Option C

def index : V → ℕ | none => 60 | some (r,s) => r.val*12+s.val

def y0 (v : V) : ℤ := (#[1, 2, -2, -1, -2, 2, -1, 1, -2, 1, 1, 2, 2, 1, 1, -2, 1, -1, 2, -2, -1, -2, 2, 1, 1, 2, -2, -1, -2, 2, -1, -1, -2, 1, -1, 2, 2, 1, 1, -2, 1, -1, 2, -2, -1, -2, 2, 1, 1, 2, -2, -1, -2, 2, -1, 1, -2, 1, 1, 2, -2] : Array ℤ)[index v]?.getD 0
def z0 (i : Fin 3) : ℕ := (#[1, 1, 1] : Array ℕ)[i.val]?.getD 0
def s0 (i : Fin 3) (v : V) : Bool :=
  ((#[432503897132631552, 36312763211071617, 20267443880534088] : Array ℕ)[i.val]?.getD 0).testBit (index v)

def route (i : Fin 59) : C := (#[(0, 1), (2, 4), (4, 1), (1, 3), (3, 0), (0, 2), (2, 5), (4, 2), (1, 0), (3, 3), (1, 6), (4, 4), (2, 1), (0, 4), (3, 6), (1, 9), (4, 11), (2, 8), (0, 11), (3, 9), (0, 7), (2, 10), (4, 7), (1, 5), (3, 2), (0, 0), (2, 3), (4, 0), (1, 2), (3, 5), (0, 3), (3, 1), (1, 4), (4, 6), (2, 9), (0, 6), (3, 4), (1, 1), (4, 3), (2, 6), (4, 9), (1, 11), (3, 8), (0, 10), (2, 7), (4, 10), (1, 8), (3, 11), (0, 9), (3, 7), (1, 10), (4, 8), (2, 11), (0, 8), (3, 10), (1, 7), (4, 5), (2, 2), (0, 5)] : Array C)[i.val]?.getD (0,0)

theorem attained : HasZebraPath 5 12 59 := by
  refine ⟨route, ?_⟩
  unfold IsPath Function.Injective
  decide +kernel

end Zebra.B5x12
