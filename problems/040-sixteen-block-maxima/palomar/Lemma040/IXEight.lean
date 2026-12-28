module

public import Lemma040.IXSpec
public import Lemma040.EPCase
public import Lemma040.EPGeometry

@[expose] public section

namespace Capacity16.IntegerExit
set_option autoImplicit false

/-- Apply the twelve-line geometry to the price on the full support. -/
theorem price_eight : Eight := by
  intro k v A w h pos large sub
  exact EPCase.eight Pencil8.geometry h pos large sub

end Capacity16.IntegerExit
