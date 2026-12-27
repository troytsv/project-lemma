module

public import Proof.Coordinates

@[expose] public section

namespace Thin.Cord

/-- The listed vertices use one family. All its middle squares occur. -/
structure Face (r n a : Nat) (x y : Point) (T : Trace Point) : Prop where
  src : T.first=x
  dst : T.last=y
  first : Band r x
  last : Band r y
  inside : ∀ ⦃p⦄, T.Has p → OnBoard r n p
  side : ∀ ⦃p⦄, T.Has p → family r p = a
  marks : ∀ p, OnBoard r n p → Band r p → family r p = a → T.Has p
  jumps : ∀ ⦃p q⦄, T.Step p q → Jump r p q

def Panel (r n a : Nat) (x y : Point) := ∃ T, Face r n a x y T

end Thin.Cord
