module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base096 : checkBase [0, 4, 9, 10, 12] = true := by decide +kernel

private theorem base097 : checkBase [0, 4, 10, 12, 13] = true := by decide +kernel

private theorem base098 : checkBase [0, 4, 10, 12, 15] = true := by decide +kernel

private theorem base099 : checkBase [0, 4, 10, 12, 17] = true := by decide +kernel

private theorem base100 : checkBase [0, 4, 10, 13, 18] = true := by decide +kernel

private theorem base101 : checkBase [0, 4, 11, 12, 14] = true := by decide +kernel

private theorem base102 : checkBase [0, 5, 6, 8, 9] = true := by decide +kernel

private theorem base103 : checkBase [0, 5, 6, 8, 18] = true := by decide +kernel

private theorem base104 : checkBase [0, 5, 6, 9, 11] = true := by decide +kernel

private theorem base105 : checkBase [0, 5, 6, 15, 18] = true := by decide +kernel

private theorem base106 : checkBase [0, 5, 7, 13, 17] = true := by decide +kernel

private theorem base107 : checkBase [0, 5, 8, 12, 14] = true := by decide +kernel

theorem checked09 : ((fiveCatalogue.drop 96).take 12).all checkBase = true := by
  change [[0, 4, 9, 10, 12], [0, 4, 10, 12, 13], [0, 4, 10, 12, 15], [0, 4, 10, 12, 17], [0, 4, 10, 13, 18], [0, 4, 11, 12, 14], [0, 5, 6, 8, 9], [0, 5, 6, 8, 18], [0, 5, 6, 9, 11], [0, 5, 6, 15, 18], [0, 5, 7, 13, 17], [0, 5, 8, 12, 14]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base096, base097, base098, base099, base100, base101, base102, base103, base104, base105, base106, base107, Bool.true_and]

end Reflection019.Extension
