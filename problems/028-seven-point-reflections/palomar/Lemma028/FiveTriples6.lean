module

public import Lemma028.FiveIndex

@[expose] public section

namespace Reflection019.FiveLinear
-- Check blocks of second indices separately to bound the kernel's working space.
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem tripleRow6_0 : normalBatch 6 (List.range' 7 9) = true := by decide +kernel
private theorem tripleRow6_1 : normalBatch 6 (List.range' 16 9) = true := by decide +kernel
private theorem tripleRow6_2 : normalBatch 6 (List.range' 25 9) = true := by decide +kernel
private theorem tripleRow6_3 : normalBatch 6 (List.range' 34 9) = true := by decide +kernel
private theorem tripleRow6_4 : normalBatch 6 (List.range' 43 2) = true := by decide +kernel
private theorem tripleRow6 : normalChecksFrom 6 = true := by
  change normalBatch 6 ((List.range' 7 9) ++ (List.range' 16 9) ++ (List.range' 25 9) ++ (List.range' 34 9) ++ (List.range' 43 2)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro tripleRow6_0 tripleRow6_1) tripleRow6_2) tripleRow6_3) tripleRow6_4)

private theorem tripleRow7_0 : normalBatch 7 (List.range' 8 9) = true := by decide +kernel
private theorem tripleRow7_1 : normalBatch 7 (List.range' 17 9) = true := by decide +kernel
private theorem tripleRow7_2 : normalBatch 7 (List.range' 26 9) = true := by decide +kernel
private theorem tripleRow7_3 : normalBatch 7 (List.range' 35 9) = true := by decide +kernel
private theorem tripleRow7_4 : normalBatch 7 (List.range' 44 1) = true := by decide +kernel
private theorem tripleRow7 : normalChecksFrom 7 = true := by
  change normalBatch 7 ((List.range' 8 9) ++ (List.range' 17 9) ++ (List.range' 26 9) ++ (List.range' 35 9) ++ (List.range' 44 1)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro (And.intro tripleRow7_0 tripleRow7_1) tripleRow7_2) tripleRow7_3) tripleRow7_4)

private theorem tripleRow8_0 : normalBatch 8 (List.range' 9 9) = true := by decide +kernel
private theorem tripleRow8_1 : normalBatch 8 (List.range' 18 9) = true := by decide +kernel
private theorem tripleRow8_2 : normalBatch 8 (List.range' 27 9) = true := by decide +kernel
private theorem tripleRow8_3 : normalBatch 8 (List.range' 36 9) = true := by decide +kernel
private theorem tripleRow8 : normalChecksFrom 8 = true := by
  change normalBatch 8 ((List.range' 9 9) ++ (List.range' 18 9) ++ (List.range' 27 9) ++ (List.range' 36 9)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro tripleRow8_0 tripleRow8_1) tripleRow8_2) tripleRow8_3)

private theorem tripleRow9_0 : normalBatch 9 (List.range' 10 9) = true := by decide +kernel
private theorem tripleRow9_1 : normalBatch 9 (List.range' 19 9) = true := by decide +kernel
private theorem tripleRow9_2 : normalBatch 9 (List.range' 28 9) = true := by decide +kernel
private theorem tripleRow9_3 : normalBatch 9 (List.range' 37 8) = true := by decide +kernel
private theorem tripleRow9 : normalChecksFrom 9 = true := by
  change normalBatch 9 ((List.range' 10 9) ++ (List.range' 19 9) ++ (List.range' 28 9) ++ (List.range' 37 8)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro tripleRow9_0 tripleRow9_1) tripleRow9_2) tripleRow9_3)

private theorem tripleRow10_0 : normalBatch 10 (List.range' 11 9) = true := by decide +kernel
private theorem tripleRow10_1 : normalBatch 10 (List.range' 20 9) = true := by decide +kernel
private theorem tripleRow10_2 : normalBatch 10 (List.range' 29 9) = true := by decide +kernel
private theorem tripleRow10_3 : normalBatch 10 (List.range' 38 7) = true := by decide +kernel
private theorem tripleRow10 : normalChecksFrom 10 = true := by
  change normalBatch 10 ((List.range' 11 9) ++ (List.range' 20 9) ++ (List.range' 29 9) ++ (List.range' 38 7)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro tripleRow10_0 tripleRow10_1) tripleRow10_2) tripleRow10_3)

private theorem tripleRow11_0 : normalBatch 11 (List.range' 12 9) = true := by decide +kernel
private theorem tripleRow11_1 : normalBatch 11 (List.range' 21 9) = true := by decide +kernel
private theorem tripleRow11_2 : normalBatch 11 (List.range' 30 9) = true := by decide +kernel
private theorem tripleRow11_3 : normalBatch 11 (List.range' 39 6) = true := by decide +kernel
private theorem tripleRow11 : normalChecksFrom 11 = true := by
  change normalBatch 11 ((List.range' 12 9) ++ (List.range' 21 9) ++ (List.range' 30 9) ++ (List.range' 39 6)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro tripleRow11_0 tripleRow11_1) tripleRow11_2) tripleRow11_3)

private theorem tripleRow12_0 : normalBatch 12 (List.range' 13 9) = true := by decide +kernel
private theorem tripleRow12_1 : normalBatch 12 (List.range' 22 9) = true := by decide +kernel
private theorem tripleRow12_2 : normalBatch 12 (List.range' 31 9) = true := by decide +kernel
private theorem tripleRow12_3 : normalBatch 12 (List.range' 40 5) = true := by decide +kernel
private theorem tripleRow12 : normalChecksFrom 12 = true := by
  change normalBatch 12 ((List.range' 13 9) ++ (List.range' 22 9) ++ (List.range' 31 9) ++ (List.range' 40 5)) = true
  simpa only [normalBatch, List.all_append, Bool.and_eq_true] using
    (And.intro (And.intro (And.intro tripleRow12_0 tripleRow12_1) tripleRow12_2) tripleRow12_3)

theorem triples6 (i : Fin 7) : normalChecksFrom (6 + i.val) = true := by
  fin_cases i
  · exact tripleRow6
  · exact tripleRow7
  · exact tripleRow8
  · exact tripleRow9
  · exact tripleRow10
  · exact tripleRow11
  · exact tripleRow12

end Reflection019.FiveLinear
