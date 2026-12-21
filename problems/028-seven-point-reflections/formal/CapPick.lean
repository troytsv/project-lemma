import CapNodes

namespace Route38
open Route7

abbrev Shelf := List (List Region)

def access (s : Shelf) (j : Nat) : Option Region := do
  let L ← s[j / 32]?
  L[j % 32]?

def select (s : Shelf) (indices : List Nat) : List Region :=
  indices.filterMap (access s)

end Route38
