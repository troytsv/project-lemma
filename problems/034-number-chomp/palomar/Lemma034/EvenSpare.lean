module

public import Lemma034.OneEdge

@[expose] public section

namespace Chomp.Chain
open Box Numbers Series

variable {n m : Nat} {A : Pool}

theorem cardOne {j : Nat} (h : j<n) (p : A j)
    (u : ∀ k, A k → k=j) : num n A = 1 := by
  unfold num
  rw [uniqueSum h,hit p]
  exact fun i _ ne => miss fun q => ne (u i q)

def drop (A : Pool) (x : Nat) := fun i => A i ∧ i≠x

end Chomp.Chain
