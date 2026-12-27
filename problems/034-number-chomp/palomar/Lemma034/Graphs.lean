module

public import Lemma034.OffsetCode

@[expose] public section

namespace Chomp.Chain.Graph
open Numbers Box Series
variable {G : Graph} {i j k l x y t : Nat} {A : Pool}

def edge (G : Graph) (i j : Nat) :=
  j<G.n ∧ ((i=j ∧ G.loop i) ∨ (i<j ∧ G.link i j))
def allVars (G : Graph) := fun i => i<G.n

end Chomp.Chain.Graph
