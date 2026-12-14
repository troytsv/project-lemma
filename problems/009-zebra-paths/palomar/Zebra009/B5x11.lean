module

public import Zebra009.Endpoint

@[expose] public section

namespace Zebra.B5x11
open Finset

abbrev C := Cell 5 11
abbrev V := Option C

def index : V → ℕ | none => 55 | some (r,s) => r.val*11+s.val

def y0 (v : V) : ℤ := (#[1, 1, 1, -1, 1, 0, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 0, 1, -1, 1, 1, 1, -1] : Array ℤ)[index v]?.getD 0
def z0 (i : Fin 1) : ℕ := (#[1] : Array ℕ)[i.val]?.getD 0
def s0 (i : Fin 1) (v : V) : Bool :=
  ((#[562951043940384] : Array ℕ)[i.val]?.getD 0).testBit (index v)

def route (i : Fin 54) : C := (#[(0, 1), (2, 4), (4, 1), (1, 3), (3, 0), (0, 2), (3, 4), (1, 1), (4, 3), (2, 0), (0, 3), (3, 1), (1, 4), (4, 6), (2, 9), (0, 6), (2, 3), (4, 0), (1, 2), (3, 5), (1, 8), (4, 10), (2, 7), (0, 10), (3, 8), (1, 5), (3, 2), (0, 4), (2, 1), (4, 4), (1, 6), (3, 9), (0, 7), (2, 10), (4, 7), (1, 9), (3, 6), (0, 8), (3, 10), (1, 7), (4, 9), (2, 6), (0, 9), (3, 7), (1, 10), (4, 8), (2, 5), (4, 2), (1, 0), (3, 3), (0, 5), (2, 8), (4, 5), (2, 2)] : Array C)[i.val]?.getD (0,0)

theorem attained : HasZebraPath 5 11 54 := by
  refine ⟨route, ?_⟩
  unfold IsPath Function.Injective
  decide +kernel

end Zebra.B5x11
