import TwentySampleOrbitCatalogue
import TwentySampleLayout4OrbitTerminal

namespace CoverForty.TwentySample.OrbitRegression
open ColorTree ColorTree.Layout4OrbitTerminal

private def marking : Fin 5 → Nat := ![170,212,263,537,1121]

private def normalization : OrbitMove :=
  ⟨456,432,![0,1,2,5,6,3,4,7,8,10,9,11,12,13,14],![0,1,2,4,3]⟩

example : normalization.Valid 3 marking := by decide +kernel
example : ¬ ({normalization with target := 928}).Valid 3 marking := by decide +kernel
example : ¬ ({normalization with lines := id}).Valid 3 marking := by decide +kernel

/-- The only byte at the terminal selects the violated triple condition.
Turning it into a disjointness hint must fail at the same physical rows. -/
example : hintCheck rejectAt 6 base pool tree (.node 0 [.node 0 []]) = false := by decide +kernel

/-- Deleting the indicated child leaves its exceptional row unaccounted for. -/
example : hintCheck rejectAt 6 base pool
    (.node [[10369],[12417],[18561],[20609],[24705]] []) (.node 0 []) = false := by decide +kernel

end CoverForty.TwentySample.OrbitRegression
