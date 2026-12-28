module

public import Lemma040.EightRaw
public import Lemma040.EightJoin

@[expose] public section

namespace Eight
set_option autoImplicit false

/-- The eight input of Capacity16.maximum_of, on the original indexed blocks. -/
theorem no_cover : ¬ ∃ B : Capacity16.Board 27, Capacity16.Cover 8 B :=
  from_root Table.root

end Eight
