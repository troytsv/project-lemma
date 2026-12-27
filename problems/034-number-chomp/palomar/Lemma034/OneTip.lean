module

public import Lemma034.PairSlots

@[expose] public section

namespace Chomp.Spikes
open Numbers Series Fan Exchange Box
variable {S U V A B : Pool} {m N x y p q i j k z : Nat}

def High (S U : Pool) (i : Nat) := safe U i ∧ ¬Atom S i

end Chomp.Spikes
