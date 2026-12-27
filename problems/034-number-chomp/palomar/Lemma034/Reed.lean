module

public import Lemma034.WarpData

@[expose] public section

namespace Chomp.Loom.Reed

open Numbers

variable {Z : Chain.Net} {D : Grid Z}

def eBit (S : Script D) (data : Register D) (y : Nat) : Bool :=
  data.cells.any fun c => decide (y = S.atCell c)

theorem eBit_sound (S : Script D) (data : Register D) (y : Nat) :
    eBit S data y = true ↔ S.E y := by
  change eBit S data y = true ↔ ∃ c, D.good c ∧ y = S.atCell c
  simp only [eBit, List.any_eq_true, decide_eq_true_eq, data.hasCell]

def tBit (S : Script D) (y : Nat) : Bool :=
  (List.range D.length).any fun i => decide (y = S.top i)

theorem tBit_sound (S : Script D) (y : Nat) : tBit S y = true ↔ S.T y := by
  change tBit S y = true ↔ ∃ i, i < D.length ∧ y = S.top i
  simp only [tBit, List.any_eq_true, List.mem_range, decide_eq_true_eq]

def pairBit (S : Script D) (data : Register D) (y : Nat) : Bool :=
  data.cells.any fun c => data.cells.any fun v => decide (y = S.atCell c + S.atCell v)

theorem pairBit_sound (S : Script D) (data : Register D) (y : Nat) :
    pairBit S data y = true ↔ ∃ x z, S.E x ∧ S.E z ∧ y = x + z := by
  simp only [pairBit, List.any_eq_true, decide_eq_true_eq, data.hasCell]
  constructor
  · rintro ⟨c, a, v, b, e⟩
    exact ⟨S.atCell c, S.atCell v, ⟨c, a, rfl⟩, ⟨v, b, rfl⟩, e⟩
  · rintro ⟨_, _, ⟨c, a, rfl⟩, ⟨v, b, rfl⟩, e⟩
    exact ⟨c, a, v, b, e⟩

def seedBit (S : Script D) (data : Register D) (y : Nat) : Bool :=
  data.blocks.any fun h => data.cells.any fun c =>
    decide (S.atCell c ≠ S.point h false ∧ S.seed h = S.atCell c + y)

theorem seedBit_sound (S : Script D) (data : Register D) (y : Nat) :
    seedBit S data y = true ↔ ∃ h, S.extra y h := by
  simp only [seedBit, List.any_eq_true, decide_eq_true_eq, data.hasBlock, data.hasCell,
    Script.extra]
  constructor
  · rintro ⟨h, o, c, v, ne, e⟩
    exact ⟨h, o, S.atCell c, ⟨c, v, rfl⟩, ne, e⟩
  · rintro ⟨h, o, _, ⟨c, v, rfl⟩, ne, e⟩
    exact ⟨h, o, c, v, ne, e⟩

def wBit (S : Script D) (data : Register D) (y : Nat) : Bool :=
  (!tBit S y && pairBit S data y) || seedBit S data y

private theorem not_true_iff (b : Bool) : (!b) = true ↔ ¬b = true := by
  cases b <;> decide

theorem wBit_sound (S : Script D) (data : Register D) (y : Nat) :
    wBit S data y = true ↔ S.W y := by
  simp only [wBit, Bool.or_eq_true, Bool.and_eq_true, not_true_iff, tBit_sound,
    pairBit_sound, seedBit_sound, Script.W]

def shiftBit (k : Nat) (b : Nat → Bool) (x : Nat) : Bool :=
  if k ≤ x then b (x-k) else false

private theorem shiftBit_sound {U : Pool} {b : Nat → Bool}
    (sound : ∀ x, b x = true ↔ U x) (k x : Nat) :
    shiftBit k b x = true ↔ Band.shift k U x := by
  unfold shiftBit Band.shift
  by_cases h : k ≤ x
  · rw [ite_eq_left h, sound]
    constructor
    · intro v
      exact ⟨x-k, v, by omega⟩
    · rintro ⟨p, v, e⟩
      rwa [show x-k = p by omega]
  · simp only [ite_eq_right h, Bool.false_eq_true, false_iff]
    rintro ⟨p, _, e⟩
    omega

def bandBit (S : Script D) (data : Register D) (x : Nat) : Bool :=
  if 54*scale D ≤ x then true else
    decide (x = 0) ||
      (shiftBit (24*scale D) (eBit S data) x || shiftBit (48*scale D) (wBit S data) x)

private theorem bandBit_sound (S : Script D) (data : Register D) (x : Nat) :
    bandBit S data x = true ↔ Band.bands (scale D) S.E S.W x := by
  by_cases h : 54*scale D ≤ x
  · simp [bandBit, Band.bands, h]
  · rw [bandBit, ite_eq_right h]
    simp only [Band.bands, h, or_false, Bool.or_eq_true,
      decide_eq_true_eq, shiftBit_sound (eBit_sound S data), shiftBit_sound (wBit_sound S data)]

def bit (S : Script D) (data : Register D) (m x : Nat) : Bool :=
  if x = 0 then true else shiftBit m (bandBit S data) x

theorem bit_sound (S : Script D) (data : Register D) (m x : Nat) :
    bit S data m x = true ↔ S.semigroup m x := by
  change bit S data m x = true ↔ x = 0 ∨ Band.shift m (Band.bands (scale D) S.E S.W) x
  by_cases h : x = 0
  · simp [bit, h]
  · rw [bit, ite_eq_right h]
    simp only [h, false_or, shiftBit_sound (bandBit_sound S data)]

def tester (S : Script D) (data : Register D) (m : Nat) : Tester (S.semigroup m) where
  bit := bit S data m
  sound := bit_sound S data m

end Chomp.Loom.Reed
