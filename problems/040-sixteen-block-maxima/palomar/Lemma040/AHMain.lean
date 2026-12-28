module

public import Lemma040.AHFlow
public import Lemma040.AHLevel6

@[expose] public section

namespace Cov.HighSuffix.All
set_option autoImplicit false

/-- All six-row sources in the common book, with no supplied level proofs. -/
theorem derive : ∀ A ∈ Cov.PreJoin.Book.r6, Cov.HighSuffix.Derivation A :=
  pay d6

end Cov.HighSuffix.All
