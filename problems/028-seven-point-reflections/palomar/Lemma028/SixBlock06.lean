module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base060 : checkBase [0, 2, 8, 12, 17] = true := by decide +kernel

private theorem base061 : checkBase [0, 2, 9, 10, 14] = true := by decide +kernel

private theorem base062 : checkBase [0, 2, 10, 14, 15] = true := by decide +kernel

private theorem base063 : checkBase [0, 3, 4, 7, 9] = true := by decide +kernel

private theorem base064 : checkBase [0, 3, 4, 9, 12] = true := by decide +kernel

private theorem base065 : checkBase [0, 3, 4, 10, 12] = true := by decide +kernel

private theorem base066 : checkBase [0, 3, 4, 12, 18] = true := by decide +kernel

private theorem base067 : checkBase [0, 3, 5, 8, 9] = true := by decide +kernel

private theorem base068 : checkBase [0, 3, 5, 9, 11] = true := by decide +kernel

private theorem base069 : checkBase [0, 3, 5, 9, 12] = true := by decide +kernel

private theorem base070 : checkBase [0, 3, 5, 11, 15] = true := by decide +kernel

private theorem base071 : checkBase [0, 3, 7, 9, 12] = true := by decide +kernel

theorem checked06 : ((fiveCatalogue.drop 60).take 12).all checkBase = true := by
  change [[0, 2, 8, 12, 17], [0, 2, 9, 10, 14], [0, 2, 10, 14, 15], [0, 3, 4, 7, 9], [0, 3, 4, 9, 12], [0, 3, 4, 10, 12], [0, 3, 4, 12, 18], [0, 3, 5, 8, 9], [0, 3, 5, 9, 11], [0, 3, 5, 9, 12], [0, 3, 5, 11, 15], [0, 3, 7, 9, 12]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base060, base061, base062, base063, base064, base065, base066, base067, base068, base069, base070, base071, Bool.true_and]

end Reflection019.Extension
