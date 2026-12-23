module

public import Lemma028.FiveIndex

@[expose] public section

namespace Reflection019.FiveLinear
-- Check blocks of second indices separately to bound the kernel's working space.
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem tripleRow0_0 : normalBatch 0 (List.range' 1 9) = true := by decide +kernel
private theorem tripleRow0_1 : normalBatch 0 (List.range' 10 9) = true := by decide +kernel
private theorem tripleRow0_2 : normalBatch 0 (List.range' 19 9) = true := by decide +kernel
private theorem tripleRow0_3 : normalBatch 0 (List.range' 28 9) = true := by decide +kernel
private theorem tripleRow0_4 : normalBatch 0 (List.range' 37 8) = true := by decide +kernel
private theorem tripleRow0 : normalChecksFrom 0 = true := by
  change normalBatch 0 ((List.range' 1 9) ++ (List.range' 10 9) ++ (List.range' 19 9) ++ (List.range' 28 9) ++ (List.range' 37 8)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro tripleRow0_0 tripleRow0_1) tripleRow0_2) tripleRow0_3) tripleRow0_4)

private theorem tripleRow1_0 : normalBatch 1 (List.range' 2 9) = true := by decide +kernel
private theorem tripleRow1_1 : normalBatch 1 (List.range' 11 9) = true := by decide +kernel
private theorem tripleRow1_2 : normalBatch 1 (List.range' 20 9) = true := by decide +kernel
private theorem tripleRow1_3 : normalBatch 1 (List.range' 29 9) = true := by decide +kernel
private theorem tripleRow1_4 : normalBatch 1 (List.range' 38 7) = true := by decide +kernel
private theorem tripleRow1 : normalChecksFrom 1 = true := by
  change normalBatch 1 ((List.range' 2 9) ++ (List.range' 11 9) ++ (List.range' 20 9) ++ (List.range' 29 9) ++ (List.range' 38 7)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro tripleRow1_0 tripleRow1_1) tripleRow1_2) tripleRow1_3) tripleRow1_4)

private theorem tripleRow2_0 : normalBatch 2 (List.range' 3 9) = true := by decide +kernel
private theorem tripleRow2_1 : normalBatch 2 (List.range' 12 9) = true := by decide +kernel
private theorem tripleRow2_2 : normalBatch 2 (List.range' 21 9) = true := by decide +kernel
private theorem tripleRow2_3 : normalBatch 2 (List.range' 30 9) = true := by decide +kernel
private theorem tripleRow2_4 : normalBatch 2 (List.range' 39 6) = true := by decide +kernel
private theorem tripleRow2 : normalChecksFrom 2 = true := by
  change normalBatch 2 ((List.range' 3 9) ++ (List.range' 12 9) ++ (List.range' 21 9) ++ (List.range' 30 9) ++ (List.range' 39 6)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro tripleRow2_0 tripleRow2_1) tripleRow2_2) tripleRow2_3) tripleRow2_4)

private theorem tripleRow3_0 : normalBatch 3 (List.range' 4 9) = true := by decide +kernel
private theorem tripleRow3_1 : normalBatch 3 (List.range' 13 9) = true := by decide +kernel
private theorem tripleRow3_2 : normalBatch 3 (List.range' 22 9) = true := by decide +kernel
private theorem tripleRow3_3 : normalBatch 3 (List.range' 31 9) = true := by decide +kernel
private theorem tripleRow3_4 : normalBatch 3 (List.range' 40 5) = true := by decide +kernel
private theorem tripleRow3 : normalChecksFrom 3 = true := by
  change normalBatch 3 ((List.range' 4 9) ++ (List.range' 13 9) ++ (List.range' 22 9) ++ (List.range' 31 9) ++ (List.range' 40 5)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro tripleRow3_0 tripleRow3_1) tripleRow3_2) tripleRow3_3) tripleRow3_4)

private theorem tripleRow4_0 : normalBatch 4 (List.range' 5 9) = true := by decide +kernel
private theorem tripleRow4_1 : normalBatch 4 (List.range' 14 9) = true := by decide +kernel
private theorem tripleRow4_2 : normalBatch 4 (List.range' 23 9) = true := by decide +kernel
private theorem tripleRow4_3 : normalBatch 4 (List.range' 32 9) = true := by decide +kernel
private theorem tripleRow4_4 : normalBatch 4 (List.range' 41 4) = true := by decide +kernel
private theorem tripleRow4 : normalChecksFrom 4 = true := by
  change normalBatch 4 ((List.range' 5 9) ++ (List.range' 14 9) ++ (List.range' 23 9) ++ (List.range' 32 9) ++ (List.range' 41 4)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro tripleRow4_0 tripleRow4_1) tripleRow4_2) tripleRow4_3) tripleRow4_4)

private theorem tripleRow5_0 : normalBatch 5 (List.range' 6 9) = true := by decide +kernel
private theorem tripleRow5_1 : normalBatch 5 (List.range' 15 9) = true := by decide +kernel
private theorem tripleRow5_2 : normalBatch 5 (List.range' 24 9) = true := by decide +kernel
private theorem tripleRow5_3 : normalBatch 5 (List.range' 33 9) = true := by decide +kernel
private theorem tripleRow5_4 : normalBatch 5 (List.range' 42 3) = true := by decide +kernel
private theorem tripleRow5 : normalChecksFrom 5 = true := by
  change normalBatch 5 ((List.range' 6 9) ++ (List.range' 15 9) ++ (List.range' 24 9) ++ (List.range' 33 9) ++ (List.range' 42 3)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro tripleRow5_0 tripleRow5_1) tripleRow5_2) tripleRow5_3) tripleRow5_4)

theorem triples0 (i : Fin 6) : normalChecksFrom (0 + i.val) = true := by
  fin_cases i
  · exact tripleRow0
  · exact tripleRow1
  · exact tripleRow2
  · exact tripleRow3
  · exact tripleRow4
  · exact tripleRow5

end Reflection019.FiveLinear
