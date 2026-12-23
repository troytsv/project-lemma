module

public import Lemma028.FivePairData

@[expose] public section

namespace Reflection019.FiveLinear

def rowAt (i : ℕ) : Row := collisionRow ⟨i % 45, Nat.mod_lt _ (by decide)⟩

theorem rowAt_val (i : Fin 45) : rowAt i.val = collisionRow i := by
  simp only [rowAt, Nat.mod_eq_of_lt i.isLt]

def voteAt (i : Fin 45) (j : ℕ) : PairVote := (pairData i)[j - i.val - 1]!

def pairChecksFrom (i : Fin 45) : Bool :=
  (List.range' (i.val+1) (44-i.val)).all fun j => pairVoteValid (collisionRow i) (rowAt j) (voteAt i j)

def normalBatch (i : ℕ) (columns : List ℕ) : Bool :=
  columns.all fun j => (List.range' (j+1) (44-j)).all fun k =>
    normalCheck (normal (rowAt i) (rowAt j) (rowAt k))

def normalChecksFrom (i : ℕ) : Bool :=
  normalBatch i (List.range' (i+1) (44-i))

end Reflection019.FiveLinear
