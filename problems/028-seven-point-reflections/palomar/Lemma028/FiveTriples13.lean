module

public import Lemma028.FiveIndex

@[expose] public section

namespace Reflection019.FiveLinear
-- Check blocks of second indices separately to bound the kernel's working space.
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem tripleRow13_0 : normalBatch 13 (List.range' 14 9) = true := by decide +kernel
private theorem tripleRow13_1 : normalBatch 13 (List.range' 23 9) = true := by decide +kernel
private theorem tripleRow13_2 : normalBatch 13 (List.range' 32 9) = true := by decide +kernel
private theorem tripleRow13_3 : normalBatch 13 (List.range' 41 4) = true := by decide +kernel
private theorem tripleRow13 : normalChecksFrom 13 = true := by
  change normalBatch 13 ((List.range' 14 9) ++ (List.range' 23 9) ++ (List.range' 32 9) ++ (List.range' 41 4)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro tripleRow13_0 tripleRow13_1) tripleRow13_2) tripleRow13_3)

private theorem tripleRow14_0 : normalBatch 14 (List.range' 15 9) = true := by decide +kernel
private theorem tripleRow14_1 : normalBatch 14 (List.range' 24 9) = true := by decide +kernel
private theorem tripleRow14_2 : normalBatch 14 (List.range' 33 9) = true := by decide +kernel
private theorem tripleRow14_3 : normalBatch 14 (List.range' 42 3) = true := by decide +kernel
private theorem tripleRow14 : normalChecksFrom 14 = true := by
  change normalBatch 14 ((List.range' 15 9) ++ (List.range' 24 9) ++ (List.range' 33 9) ++ (List.range' 42 3)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro tripleRow14_0 tripleRow14_1) tripleRow14_2) tripleRow14_3)

private theorem tripleRow15_0 : normalBatch 15 (List.range' 16 9) = true := by decide +kernel
private theorem tripleRow15_1 : normalBatch 15 (List.range' 25 9) = true := by decide +kernel
private theorem tripleRow15_2 : normalBatch 15 (List.range' 34 9) = true := by decide +kernel
private theorem tripleRow15_3 : normalBatch 15 (List.range' 43 2) = true := by decide +kernel
private theorem tripleRow15 : normalChecksFrom 15 = true := by
  change normalBatch 15 ((List.range' 16 9) ++ (List.range' 25 9) ++ (List.range' 34 9) ++ (List.range' 43 2)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro tripleRow15_0 tripleRow15_1) tripleRow15_2) tripleRow15_3)

private theorem tripleRow16_0 : normalBatch 16 (List.range' 17 9) = true := by decide +kernel
private theorem tripleRow16_1 : normalBatch 16 (List.range' 26 9) = true := by decide +kernel
private theorem tripleRow16_2 : normalBatch 16 (List.range' 35 9) = true := by decide +kernel
private theorem tripleRow16_3 : normalBatch 16 (List.range' 44 1) = true := by decide +kernel
private theorem tripleRow16 : normalChecksFrom 16 = true := by
  change normalBatch 16 ((List.range' 17 9) ++ (List.range' 26 9) ++ (List.range' 35 9) ++ (List.range' 44 1)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro tripleRow16_0 tripleRow16_1) tripleRow16_2) tripleRow16_3)

private theorem tripleRow17_0 : normalBatch 17 (List.range' 18 9) = true := by decide +kernel
private theorem tripleRow17_1 : normalBatch 17 (List.range' 27 9) = true := by decide +kernel
private theorem tripleRow17_2 : normalBatch 17 (List.range' 36 9) = true := by decide +kernel
private theorem tripleRow17 : normalChecksFrom 17 = true := by
  change normalBatch 17 ((List.range' 18 9) ++ (List.range' 27 9) ++ (List.range' 36 9)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro tripleRow17_0 tripleRow17_1) tripleRow17_2)

private theorem tripleRow18_0 : normalBatch 18 (List.range' 19 9) = true := by decide +kernel
private theorem tripleRow18_1 : normalBatch 18 (List.range' 28 9) = true := by decide +kernel
private theorem tripleRow18_2 : normalBatch 18 (List.range' 37 8) = true := by decide +kernel
private theorem tripleRow18 : normalChecksFrom 18 = true := by
  change normalBatch 18 ((List.range' 19 9) ++ (List.range' 28 9) ++ (List.range' 37 8)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro tripleRow18_0 tripleRow18_1) tripleRow18_2)

private theorem tripleRow19_0 : normalBatch 19 (List.range' 20 9) = true := by decide +kernel
private theorem tripleRow19_1 : normalBatch 19 (List.range' 29 9) = true := by decide +kernel
private theorem tripleRow19_2 : normalBatch 19 (List.range' 38 7) = true := by decide +kernel
private theorem tripleRow19 : normalChecksFrom 19 = true := by
  change normalBatch 19 ((List.range' 20 9) ++ (List.range' 29 9) ++ (List.range' 38 7)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro tripleRow19_0 tripleRow19_1) tripleRow19_2)

private theorem tripleRow20 : normalChecksFrom 20 = true := by decide +kernel

private theorem tripleRow21 : normalChecksFrom 21 = true := by decide +kernel

private theorem tripleRow22 : normalChecksFrom 22 = true := by decide +kernel

theorem triples13 (i : Fin 10) : normalChecksFrom (13 + i.val) = true := by
  fin_cases i
  · exact tripleRow13
  · exact tripleRow14
  · exact tripleRow15
  · exact tripleRow16
  · exact tripleRow17
  · exact tripleRow18
  · exact tripleRow19
  · exact tripleRow20
  · exact tripleRow21
  · exact tripleRow22

end Reflection019.FiveLinear
