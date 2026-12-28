import AHFlow
import AHLevel6

namespace Cov.HighSuffix.All
set_option autoImplicit false

/-- All six-row sources in the common book, with no supplied level proofs. -/
theorem derive : ∀ A ∈ Cov.PreJoin.Book.r6, Cov.HighSuffix.Derivation A :=
  pay d6

end Cov.HighSuffix.All
