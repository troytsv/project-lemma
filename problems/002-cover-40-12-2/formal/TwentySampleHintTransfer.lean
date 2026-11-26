import TwentySampleHintTree
import TwentySampleFastTest

namespace CoverForty.TwentySample
open ColorTree

theorem empty_of_hints {k : Nat} {base pool : List Nat} {tree : Tree} {hints : Hints}
    (checked : hintCheck rejectAt k base pool tree hints = true) : EmptyPacking k base pool :=
  sparseSound rowTest k base pool tree (hintCheck_to_sparse rejectAt_sound _ _ _ _ _ checked)

#print axioms empty_of_hints
end CoverForty.TwentySample
