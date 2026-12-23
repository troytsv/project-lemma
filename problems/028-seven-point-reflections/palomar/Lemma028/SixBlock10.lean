module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base108 : checkBase [0, 5, 8, 12, 18] = true := by decide +kernel

private theorem base109 : checkBase [0, 5, 8, 14, 18] = true := by decide +kernel

private theorem base110 : checkBase [0, 5, 9, 15, 17] = true := by decide +kernel

private theorem base111 : checkBase [0, 6, 7, 9, 10] = true := by decide +kernel

private theorem base112 : checkBase [0, 6, 7, 9, 21] = true := by decide +kernel

private theorem base113 : checkBase [0, 6, 8, 9, 11] = true := by decide +kernel

private theorem base114 : checkBase [0, 6, 8, 9, 13] = true := by decide +kernel

private theorem base115 : checkBase [0, 6, 8, 9, 24] = true := by decide +kernel

private theorem base116 : checkBase [0, 6, 10, 11, 13] = true := by decide +kernel

private theorem base117 : checkBase [0, 6, 10, 13, 18] = true := by decide +kernel

private theorem base118 : checkBase [0, 6, 10, 15, 18] = true := by decide +kernel

private theorem base119 : checkBase [0, 6, 14, 15, 18] = true := by decide +kernel

theorem checked10 : ((fiveCatalogue.drop 108).take 12).all checkBase = true := by
  change [[0, 5, 8, 12, 18], [0, 5, 8, 14, 18], [0, 5, 9, 15, 17], [0, 6, 7, 9, 10], [0, 6, 7, 9, 21], [0, 6, 8, 9, 11], [0, 6, 8, 9, 13], [0, 6, 8, 9, 24], [0, 6, 10, 11, 13], [0, 6, 10, 13, 18], [0, 6, 10, 15, 18], [0, 6, 14, 15, 18]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base108, base109, base110, base111, base112, base113, base114, base115, base116, base117, base118, base119, Bool.true_and]

end Reflection019.Extension
