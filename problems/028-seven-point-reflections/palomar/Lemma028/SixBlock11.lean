module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base120 : checkBase [0, 6, 14, 18, 21] = true := by decide +kernel

private theorem base121 : checkBase [0, 6, 15, 16, 18] = true := by decide +kernel

private theorem base122 : checkBase [0, 6, 15, 17, 18] = true := by decide +kernel

private theorem base123 : checkBase [0, 7, 8, 10, 11] = true := by decide +kernel

private theorem base124 : checkBase [0, 7, 8, 11, 13] = true := by decide +kernel

private theorem base125 : checkBase [0, 7, 9, 12, 13] = true := by decide +kernel

private theorem base126 : checkBase [0, 7, 10, 12, 16] = true := by decide +kernel

private theorem base127 : checkBase [0, 8, 9, 11, 12] = true := by decide +kernel

private theorem base128 : checkBase [0, 8, 9, 12, 14] = true := by decide +kernel

private theorem base129 : checkBase [0, 8, 10, 11, 15] = true := by decide +kernel

private theorem base130 : checkBase [0, 8, 10, 13, 14] = true := by decide +kernel

private theorem base131 : checkBase [0, 8, 10, 14, 15] = true := by decide +kernel

theorem checked11 : ((fiveCatalogue.drop 120).take 12).all checkBase = true := by
  change [[0, 6, 14, 18, 21], [0, 6, 15, 16, 18], [0, 6, 15, 17, 18], [0, 7, 8, 10, 11], [0, 7, 8, 11, 13], [0, 7, 9, 12, 13], [0, 7, 10, 12, 16], [0, 8, 9, 11, 12], [0, 8, 9, 12, 14], [0, 8, 10, 11, 15], [0, 8, 10, 13, 14], [0, 8, 10, 14, 15]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base120, base121, base122, base123, base124, base125, base126, base127, base128, base129, base130, base131, Bool.true_and]

end Reflection019.Extension
