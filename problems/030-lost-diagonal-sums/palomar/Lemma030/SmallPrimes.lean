module

public import Lemma030.SixWindows
public import Lemma030.ShortWindows

@[expose] public section

/-! The primes below the short-interval cutoff. -/
namespace Reflection
open Finset

local instance palomarPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance palomarPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance palomarPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance palomarPrime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

abbrev bad (n k : ℕ) {p : ℕ} (B : Finset (ZMod p)) :=
  B.card = n ∧ Free B ∧ (values B).card < k

theorem a4_11 : ∀ t : ZMod 11, bad 4 12 (points a4 t) → t = 4 ∨ t = 9 := by decide +kernel
theorem a4_13 : ∀ t : ZMod 13, bad 4 12 (points a4 t) → t = 9 := by decide +kernel
theorem a4_17 : ∀ t : ZMod 17, ¬ bad 4 12 (points a4 t) := by decide +kernel
theorem a4_19 : ∀ t : ZMod 19, ¬ bad 4 12 (points a4 t) := by decide +kernel

theorem b4_11 : ∀ t : ZMod 11, bad 4 12 (points b4 t) → t = 5 := by decide +kernel
theorem b4_13 : ∀ t : ZMod 13, bad 4 12 (points b4 t) → t = 4 ∨ t = 8 := by decide +kernel
theorem b4_17 : ∀ t : ZMod 17, ¬ bad 4 12 (points b4 t) := by decide +kernel
theorem b4_19 : ∀ t : ZMod 19, ¬ bad 4 12 (points b4 t) := by decide +kernel

theorem a5_17 : ∀ t : ZMod 17, ¬ bad 5 16 (points a5 t) := by decide +kernel
theorem a5_19 : ∀ t : ZMod 19, ¬ bad 5 16 (points a5 t) := by decide +kernel

theorem a6_19 : ∀ t : ZMod 19, ¬ bad 6 19 (points a6 t) := by decide +kernel

theorem b5_17 : ∀ t : ZMod 17, ¬ bad 5 16 (points b5 t) := by decide +kernel
theorem b5_19 : ∀ t : ZMod 19, ¬ bad 5 16 (points b5 t) := by decide +kernel

theorem b6_19 : ∀ t : ZMod 19, ¬ bad 6 19 (points b6 t) := by decide +kernel

theorem c5_17 : ∀ t : ZMod 17, ¬ bad 5 16 (points c5 t) := by decide +kernel
theorem c5_19 : ∀ t : ZMod 19, ¬ bad 5 16 (points c5 t) := by decide +kernel

theorem c6_19 : ∀ t : ZMod 19, ¬ bad 6 19 (points c6 t) := by decide +kernel

theorem d5_17 : ∀ t : ZMod 17, ¬ bad 5 16 (points d5 t) := by decide +kernel
theorem d5_19 : ∀ t : ZMod 19, ¬ bad 5 16 (points d5 t) := by decide +kernel

theorem d6_19 : ∀ t : ZMod 19, bad 6 19 (points d6 t) → t = 12 := by decide +kernel

end Reflection
