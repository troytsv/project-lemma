import FivePairData

namespace Reflection019.FiveLinear

def rowAt (i : ℕ) : Row := collisionRow ⟨i % 45, Nat.mod_lt _ (by decide)⟩

theorem rowAt_val (i : Fin 45) : rowAt i.val = collisionRow i := by
  simp only [rowAt, Nat.mod_eq_of_lt i.isLt]

def voteAt (i : Fin 45) (j : ℕ) : PairVote := (pairData i)[j - i.val - 1]!

def pairChecksFrom (i : Fin 45) : Bool :=
  (List.range' (i.val+1) (44-i.val)).all fun j => pairVoteValid (collisionRow i) (rowAt j) (voteAt i j)

def normalChecksFrom (i : ℕ) : Bool :=
  (List.range' (i+1) (44-i)).all fun j => (List.range' (j+1) (44-j)).all fun k =>
    normalCheck (normal (rowAt i) (rowAt j) (rowAt k))

-- Each triple check uses the signed minors of three prospective collision rows.
-- Sorting the row indices reduces the kernel check to 45 choose 3 triples.

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem line_cert (i : Fin 45) : (collisionRow i).dot (firstData i) = 0 ∧
    17 ≤ valueCount (firstData i) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_checked (i : Fin 45) : pairChecksFrom i = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normal_checked (i : Fin 45) : normalChecksFrom i.val = true := by
  fin_cases i <;> decide +kernel

theorem pair_cert {i j : Fin 45} (hij : i < j) :
    pairVoteValid (collisionRow i) (collisionRow j) (voteAt i j.val) = true := by
  have hmem : j.val ∈ List.range' (i.val+1) (44-i.val) := by
    rw [List.mem_range'_1]
    have := i.isLt
    have := j.isLt
    have : i.val < j.val := hij
    omega
  have h := List.all_eq_true.mp (pair_checked i) j.val hmem
  rwa [rowAt_val j] at h

theorem normal_cert {i j k : Fin 45} (hij : i < j) (hjk : j < k) :
    normalCheck (normal (collisionRow i) (collisionRow j) (collisionRow k)) = true := by
  have hmem {i j : Fin 45} (hij : i < j) : j.val ∈ List.range' (i.val+1) (44-i.val) := by
    rw [List.mem_range'_1]
    have := i.isLt
    have := j.isLt
    have : i.val < j.val := hij
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp (normal_checked i) j.val (hmem hij)) k.val (hmem hjk)
  rwa [rowAt_val i, rowAt_val j, rowAt_val k] at h

end Reflection019.FiveLinear
