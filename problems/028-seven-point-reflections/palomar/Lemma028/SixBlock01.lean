module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base000 : checkBase [0, 1, 3, 4, 9] = true := by decide +kernel

private theorem base001 : checkBase [0, 1, 3, 4, 10] = true := by decide +kernel

private theorem base002 : checkBase [0, 1, 3, 4, 11] = true := by decide +kernel

private theorem base003 : checkBase [0, 1, 3, 4, 12] = true := by decide +kernel

private theorem base004 : checkBase [0, 1, 3, 7, 8] = true := by decide +kernel

private theorem base005 : checkBase [0, 1, 3, 7, 9] = true := by decide +kernel

private theorem base006 : checkBase [0, 1, 3, 9, 12] = true := by decide +kernel

private theorem base007 : checkBase [0, 1, 3, 9, 13] = true := by decide +kernel

private theorem base008 : checkBase [0, 1, 3, 12, 18] = true := by decide +kernel

private theorem base009 : checkBase [0, 1, 4, 6, 9] = true := by decide +kernel

private theorem base010 : checkBase [0, 1, 4, 6, 10] = true := by decide +kernel

private theorem base011 : checkBase [0, 1, 4, 6, 13] = true := by decide +kernel

theorem checked01 : ((fiveCatalogue.drop 0).take 12).all checkBase = true := by
  change [[0, 1, 3, 4, 9], [0, 1, 3, 4, 10], [0, 1, 3, 4, 11], [0, 1, 3, 4, 12], [0, 1, 3, 7, 8], [0, 1, 3, 7, 9], [0, 1, 3, 9, 12], [0, 1, 3, 9, 13], [0, 1, 3, 12, 18], [0, 1, 4, 6, 9], [0, 1, 4, 6, 10], [0, 1, 4, 6, 13]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base000, base001, base002, base003, base004, base005, base006, base007, base008, base009, base010, base011, Bool.true_and]

end Reflection019.Extension
