module

public import Mathlib.Data.Finset.Union

@[expose] public section

namespace SparseCritical

def fullReflections {G : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset G) :
    Finset G :=
  B.biUnion (fun b => B.image (fun c => b + b - c))

def APFree {G : Type*} [AddCommGroup G] (B : Finset G) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = b + b → a = b

end SparseCritical
