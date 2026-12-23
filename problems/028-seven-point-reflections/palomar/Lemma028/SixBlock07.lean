module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base072 : checkBase [0, 3, 7, 9, 13] = true := by decide +kernel

private theorem base073 : checkBase [0, 3, 7, 9, 21] = true := by decide +kernel

private theorem base074 : checkBase [0, 3, 7, 13, 15] = true := by decide +kernel

private theorem base075 : checkBase [0, 3, 7, 15, 21] = true := by decide +kernel

private theorem base076 : checkBase [0, 3, 8, 9, 12] = true := by decide +kernel

private theorem base077 : checkBase [0, 3, 8, 10, 14] = true := by decide +kernel

private theorem base078 : checkBase [0, 3, 8, 12, 18] = true := by decide +kernel

private theorem base079 : checkBase [0, 3, 9, 10, 12] = true := by decide +kernel

private theorem base080 : checkBase [0, 3, 9, 11, 12] = true := by decide +kernel

private theorem base081 : checkBase [0, 3, 12, 13, 18] = true := by decide +kernel

private theorem base082 : checkBase [0, 3, 12, 14, 18] = true := by decide +kernel

private theorem base083 : checkBase [0, 3, 12, 16, 18] = true := by decide +kernel

theorem checked07 : ((fiveCatalogue.drop 72).take 12).all checkBase = true := by
  change [[0, 3, 7, 9, 13], [0, 3, 7, 9, 21], [0, 3, 7, 13, 15], [0, 3, 7, 15, 21], [0, 3, 8, 9, 12], [0, 3, 8, 10, 14], [0, 3, 8, 12, 18], [0, 3, 9, 10, 12], [0, 3, 9, 11, 12], [0, 3, 12, 13, 18], [0, 3, 12, 14, 18], [0, 3, 12, 16, 18]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base072, base073, base074, base075, base076, base077, base078, base079, base080, base081, base082, base083, Bool.true_and]

end Reflection019.Extension
