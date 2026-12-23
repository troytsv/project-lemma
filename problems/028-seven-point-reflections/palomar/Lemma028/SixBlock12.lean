module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base132 : checkBase [0, 9, 10, 13, 15] = true := by decide +kernel

private theorem base133 : checkBase [0, 10, 11, 14, 16] = true := by decide +kernel

private theorem base134 : checkBase [0, 10, 12, 13, 18] = true := by decide +kernel

private theorem base135 : checkBase [0, 10, 12, 15, 16] = true := by decide +kernel

private theorem base136 : checkBase [0, 10, 12, 16, 17] = true := by decide +kernel

private theorem base137 : checkBase [0, 11, 12, 14, 18] = true := by decide +kernel

private theorem base138 : checkBase [0, 11, 12, 15, 17] = true := by decide +kernel

private theorem base139 : checkBase [0, 12, 13, 16, 18] = true := by decide +kernel

private theorem base140 : checkBase [0, 12, 14, 15, 21] = true := by decide +kernel

private theorem base141 : checkBase [0, 12, 14, 17, 18] = true := by decide +kernel

private theorem base142 : checkBase [0, 12, 14, 18, 21] = true := by decide +kernel

private theorem base143 : checkBase [0, 15, 16, 18, 24] = true := by decide +kernel

theorem checked12 : ((fiveCatalogue.drop 132).take 12).all checkBase = true := by
  change [[0, 9, 10, 13, 15], [0, 10, 11, 14, 16], [0, 10, 12, 13, 18], [0, 10, 12, 15, 16], [0, 10, 12, 16, 17], [0, 11, 12, 14, 18], [0, 11, 12, 15, 17], [0, 12, 13, 16, 18], [0, 12, 14, 15, 21], [0, 12, 14, 17, 18], [0, 12, 14, 18, 21], [0, 15, 16, 18, 24]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base132, base133, base134, base135, base136, base137, base138, base139, base140, base141, base142, base143, Bool.true_and]

end Reflection019.Extension
