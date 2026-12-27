module

public import Lemma034.EvenSpare

@[expose] public section

namespace Chomp.Chain
open Numbers Box Series

structure Graph where
  n : Nat
  loop : Pool
  link : Nat → Nat → Prop

end Chomp.Chain
