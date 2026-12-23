module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base024 : checkBase [0, 1, 6, 7, 9] = true := by decide +kernel

private theorem base025 : checkBase [0, 1, 7, 10, 12] = true := by decide +kernel

private theorem base026 : checkBase [0, 1, 8, 10, 14] = true := by decide +kernel

private theorem base027 : checkBase [0, 1, 8, 12, 14] = true := by decide +kernel

private theorem base028 : checkBase [0, 2, 3, 5, 9] = true := by decide +kernel

private theorem base029 : checkBase [0, 2, 3, 5, 11] = true := by decide +kernel

private theorem base030 : checkBase [0, 2, 3, 7, 8] = true := by decide +kernel

private theorem base031 : checkBase [0, 2, 3, 7, 9] = true := by decide +kernel

private theorem base032 : checkBase [0, 2, 3, 7, 13] = true := by decide +kernel

private theorem base033 : checkBase [0, 2, 3, 8, 9] = true := by decide +kernel

private theorem base034 : checkBase [0, 2, 3, 8, 10] = true := by decide +kernel

private theorem base035 : checkBase [0, 2, 3, 8, 12] = true := by decide +kernel

theorem checked03 : ((fiveCatalogue.drop 24).take 12).all checkBase = true := by
  change [[0, 1, 6, 7, 9], [0, 1, 7, 10, 12], [0, 1, 8, 10, 14], [0, 1, 8, 12, 14], [0, 2, 3, 5, 9], [0, 2, 3, 5, 11], [0, 2, 3, 7, 8], [0, 2, 3, 7, 9], [0, 2, 3, 7, 13], [0, 2, 3, 8, 9], [0, 2, 3, 8, 10], [0, 2, 3, 8, 12]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base024, base025, base026, base027, base028, base029, base030, base031, base032, base033, base034, base035, Bool.true_and]

end Reflection019.Extension
