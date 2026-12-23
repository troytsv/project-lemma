module

public import Lemma028.FiveRows
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.FiveLinear

open Finset

def valueCount (r : Row) : ℕ := (outRows.map fun t => t.dot r).dedup.length

theorem valueCount_eq (r : Row) :
    valueCount r = (univ.image fun i : Fin 20 => (out i).dot r).card := by
  let l := (outRows.map fun t => t.dot r).dedup
  have hdata : outRows = (List.finRange 20).map out := by decide +kernel
  have he : l.toFinset = (univ.image fun i : Fin 20 => (out i).dot r) := by
    ext z
    simp [l, hdata, List.map_map, Function.comp_def]
  rw [← he, List.toFinset_card_of_nodup (List.nodup_dedup _)]
  rfl

inductive PairVote where
  | witness (probe projection : Row)
  | sign (coordinate : Fin 4)
  | ap (rowIndex : ℕ) (scale first second : ℤ)
  deriving Inhabited

def pairVoteValid (r s : Row) (v : PairVote) : Bool :=
  match v with
  | .witness probe q => decide (q = normal r s probe ∧ 17 ≤ valueCount q)
  | .sign i => oneSign (anti r s i)
  | .ap i k a b => decide
      (i < apRows.length ∧ k ≠ 0 ∧ apRows[i]!.smul k = (r.smul a).add (s.smul b))

def uniSign (r : Row) : Bool :=
  decide (0 < r.a ∧ 0 < r.b ∧ 0 < r.c ∧ 0 < r.d) ||
  decide (r.a < 0 ∧ r.b < 0 ∧ r.c < 0 ∧ r.d < 0)

def baseGap (b : List ℤ) : Row :=
  ⟨b[1]! - b[0]!, b[2]! - b[1]!, b[3]! - b[2]!, b[4]! - b[3]!⟩

def proportional (r s : Row) : Bool :=
  decide (s.a ≠ 0 ∧ r.a*s.b = s.a*r.b ∧ r.a*s.c = s.a*r.c ∧ r.a*s.d = s.a*r.d)

def normalCheck (n : Row) : Bool :=
  decide (n = Row.zero) || !uniSign n || apRows.any (fun r => decide (r.dot n = 0)) ||
  decide (17 ≤ valueCount n) || fiveCatalogue.any (proportional n ∘ baseGap)

end Reflection019.FiveLinear
