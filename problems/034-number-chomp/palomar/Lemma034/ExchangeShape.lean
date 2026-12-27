module

public import Lemma034.Actual

@[expose] public section

namespace Chomp.Exchange
open Numbers Series

def PF (S : Pool) (z : Nat) := ¬S z ∧ ∀ u, safe S u → S (z+u)
def Atom (S : Pool) (z : Nat) := safe S z ∧ ∀ u v, S u → S v → z=u+v → u=0 ∨ v=0

end Chomp.Exchange
