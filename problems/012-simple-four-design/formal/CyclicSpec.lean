import TripleDeck

namespace Design13.CyclicSpec

-- This contract starts from a Boolean selection among the physical six-subsets.
def rot (b s : Nat) := (b * 2^s) % 8192 + b / 2^(13-s)
def pointSubsets (k : Nat) := TripleDeck.subsets 13 k
def blocks (pick : Nat → Bool) := (pointSubsets 6).filter pick
def translationClosed (pick : Nat → Bool) : Prop :=
  ∀ b ∈ pointSubsets 6, ∀ s ∈ List.range 13, pick (rot b s) = pick b
def fourRepresentatives := (pointSubsets 4).filter (fun q =>
  (List.range 13).all (fun i => q ≤ rot q i))
def squaredOrbitError (pick : Nat → Bool) : Nat :=
  (fourRepresentatives.map (fun q =>
    let hits := (blocks pick).countP (fun b => q &&& b == q)
    ((hits - 6) + (6 - hits)) ^ 2)).sum

def gap : Prop := ∀ pick : Nat → Bool, translationClosed pick → (blocks pick).length = 286 →
    squaredOrbitError pick = 0 ∨ 6 ≤ squaredOrbitError pick

def sharp : Prop :=
  (∃ pick : Nat → Bool, translationClosed pick ∧ (blocks pick).length = 286 ∧
    squaredOrbitError pick = 6) ∧
  (∀ pick : Nat → Bool, translationClosed pick → (blocks pick).length = 286 →
    0 < squaredOrbitError pick → 6 ≤ squaredOrbitError pick)

end Design13.CyclicSpec
