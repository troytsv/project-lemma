module

public import Lemma028.ReflectionCore
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Balanced28
open Finset

/-- Two different equal-output comparisons with the same ordered target pair. -/
structure Fork (A : Finset ℤ) (a b u v c d : ℤ) : Prop where
  ha : a ∈ A
  hb : b ∈ A
  hu : u ∈ A
  hv : v ∈ A
  hc : c ∈ A
  hd : d ∈ A
  cd : c ≠ d
  au : a ≠ u
  first : 2*a-c = 2*b-d
  second : 2*u-c = 2*v-d

end Balanced28
