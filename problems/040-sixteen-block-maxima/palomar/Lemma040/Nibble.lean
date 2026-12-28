module

public import Lemma040.Dual

@[expose] public section

namespace Cov

-- Hex digit i, counted from the right, stores the weight of i.
def nibbleWeight (i : Nat) : Nat :=
  (0x4332322132212110 >>> (i * 4)) % 16

private theorem nibble_table : ∀ i : Nat, i < 16 →
    nibbleWeight i = ((List.range 4).filter i.testBit).length := by
  decide +kernel

private def nibbleIndices (k : Nat) : List Nat :=
  (List.range 4).map (fun i => k + i)

private theorem nibble_shift (z k : Nat) :
    nibbleWeight ((z >>> k) % 16) = ((nibbleIndices k).filter z.testBit).length := by
  rw [nibble_table ((z >>> k) % 16) (Nat.mod_lt _ (by decide)),
      nibbleIndices, List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  change Nat.testBit ((z >>> k) % 2^4) i = z.testBit (k + i)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true (List.mem_range.mp hi), Bool.true_and]

/-- Count the common labels in 0 through 15, then subtract one with saturation. -/
def fastCoeff (x y : Nat) : Nat :=
  let z := x &&& y
  nibbleWeight (z % 16) + nibbleWeight ((z >>> 4) % 16) +
    nibbleWeight ((z >>> 8) % 16) + nibbleWeight ((z >>> 12) % 16) - 1

theorem fastCoeff_eq (x y : Nat) : fastCoeff x y = coeff x y := by
  have bits : (fun i => x.testBit i && y.testBit i) = Nat.testBit (x &&& y) :=
    funext (fun i => (Nat.testBit_and x y i).symm)
  have split16 : List.range 16 =
      ((nibbleIndices 0 ++ nibbleIndices 4) ++ nibbleIndices 8) ++ nibbleIndices 12 := by
    decide
  rw [coeff, bits, split16]
  simp only [fastCoeff, List.filter_append, List.length_append, ← nibble_shift,
    Nat.shiftRight_zero]

end Cov
