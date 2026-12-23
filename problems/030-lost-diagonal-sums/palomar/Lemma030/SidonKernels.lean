module

public import Lemma030.SmallPrimes

@[expose] public section

/-! Short checks for the two possible orders in the Sidon case. -/

namespace Reflection
open Finset

def orbit (p : ℕ) (a : ZMod p) : Finset (ZMod p) :=
  (range 10).biUnion fun i => {(2 : ZMod p)^i*a,-((2 : ZMod p)^i*a)}

def room {p : ℕ} (H : Finset (ZMod p)) :=
  {x ∈ H | x-1 ∈ H ∧ x ≠ 2 ∧ x ≠ -1 ∧ x+x ≠ 1}

abbrev ruled {p : ℕ} (H : Finset (ZMod p)) :=
  ∀ x ∈ room H, ∀ y ∈ room H, ∀ z ∈ room H,
    x.val < y.val → y.val < z.val → ¬ bad 5 16 {0,1,x,y,z}

lemma orbit31 : (orbit 31 1).card = 10 ∧
    ∀ v : ZMod 31, v ≠ 0 → v ∉ orbit 31 1 →
    (orbit 31 1 ∪ orbit 31 v).card = 20 ∧
      (orbit 31 v = orbit 31 3 ∨ orbit 31 v = orbit 31 5) := by decide +kernel

lemma ruled31a : ruled (orbit 31 1 ∪ orbit 31 3) := by
  unfold ruled
  rw [show room (orbit 31 1 ∪ orbit 31 3) = {3,4,7,8,15,17,24,25,28,29} by decide +kernel]
  decide +kernel
lemma ruled31b : ruled (orbit 31 1 ∪ orbit 31 5) := by
  unfold ruled
  rw [show room (orbit 31 1 ∪ orbit 31 5) = {5,9,10,11,21,22,23,27} by decide +kernel]
  decide +kernel
lemma orbit41 : (orbit 41 1).card = 20 := by decide +kernel
lemma ruled41 : ruled (orbit 41 1) := by
  unfold ruled
  rw [show room (orbit 41 1) = {5,9,10,32,33,37} by decide +kernel]
  decide +kernel

end Reflection
