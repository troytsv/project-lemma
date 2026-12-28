module

public import Lemma040.ALRows
public import Lemma040.LJAccess

@[expose] public section

namespace Heavy.AllLow
set_option autoImplicit false

/-- The precise input expected by Heavy16.Certificate.via_index. -/
theorem suffixes : Heavy16.Certificate.Suffixes (fun A => A ∈ Cov.PreJoin.Book.r6) :=
  rows

end Heavy.AllLow
