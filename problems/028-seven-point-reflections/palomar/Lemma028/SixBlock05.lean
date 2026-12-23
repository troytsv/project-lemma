module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base048 : checkBase [0, 2, 6, 7, 9] = true := by decide +kernel

private theorem base049 : checkBase [0, 2, 6, 8, 9] = true := by decide +kernel

private theorem base050 : checkBase [0, 2, 6, 8, 11] = true := by decide +kernel

private theorem base051 : checkBase [0, 2, 6, 9, 14] = true := by decide +kernel

private theorem base052 : checkBase [0, 2, 6, 13, 14] = true := by decide +kernel

private theorem base053 : checkBase [0, 2, 6, 15, 18] = true := by decide +kernel

private theorem base054 : checkBase [0, 2, 7, 8, 10] = true := by decide +kernel

private theorem base055 : checkBase [0, 2, 7, 10, 11] = true := by decide +kernel

private theorem base056 : checkBase [0, 2, 8, 9, 12] = true := by decide +kernel

private theorem base057 : checkBase [0, 2, 8, 11, 12] = true := by decide +kernel

private theorem base058 : checkBase [0, 2, 8, 12, 13] = true := by decide +kernel

private theorem base059 : checkBase [0, 2, 8, 12, 15] = true := by decide +kernel

theorem checked05 : ((fiveCatalogue.drop 48).take 12).all checkBase = true := by
  change [[0, 2, 6, 7, 9], [0, 2, 6, 8, 9], [0, 2, 6, 8, 11], [0, 2, 6, 9, 14], [0, 2, 6, 13, 14], [0, 2, 6, 15, 18], [0, 2, 7, 8, 10], [0, 2, 7, 10, 11], [0, 2, 8, 9, 12], [0, 2, 8, 11, 12], [0, 2, 8, 12, 13], [0, 2, 8, 12, 15]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base048, base049, base050, base051, base052, base053, base054, base055, base056, base057, base058, base059, Bool.true_and]

end Reflection019.Extension
