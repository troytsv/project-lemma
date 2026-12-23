module

public import Lemma028.FiveTriples0
public import Lemma028.FiveTriples6
public import Lemma028.FiveTriples13
public import Lemma028.FiveTriples23

@[expose] public section

namespace Reflection019.FiveLinear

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
  by_cases h6 : i.val < 6
  · rw [show i.val = 0 + (i.val - 0) by omega]
    exact triples0 ⟨i.val - 0, by omega⟩
  by_cases h13 : i.val < 13
  · rw [show i.val = 6 + (i.val - 6) by omega]
    exact triples6 ⟨i.val - 6, by omega⟩
  by_cases h23 : i.val < 23
  · rw [show i.val = 13 + (i.val - 13) by omega]
    exact triples13 ⟨i.val - 13, by omega⟩
  by_cases h45 : i.val < 45
  · rw [show i.val = 23 + (i.val - 23) by omega]
    exact triples23 ⟨i.val - 23, by omega⟩
  omega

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
