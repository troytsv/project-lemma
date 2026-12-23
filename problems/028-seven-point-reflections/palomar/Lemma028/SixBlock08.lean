module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base084 : checkBase [0, 4, 5, 7, 13] = true := by decide +kernel

private theorem base085 : checkBase [0, 4, 5, 7, 15] = true := by decide +kernel

private theorem base086 : checkBase [0, 4, 5, 12, 14] = true := by decide +kernel

private theorem base087 : checkBase [0, 4, 6, 7, 9] = true := by decide +kernel

private theorem base088 : checkBase [0, 4, 6, 7, 18] = true := by decide +kernel

private theorem base089 : checkBase [0, 4, 6, 9, 10] = true := by decide +kernel

private theorem base090 : checkBase [0, 4, 6, 9, 16] = true := by decide +kernel

private theorem base091 : checkBase [0, 4, 6, 10, 11] = true := by decide +kernel

private theorem base092 : checkBase [0, 4, 6, 10, 13] = true := by decide +kernel

private theorem base093 : checkBase [0, 4, 6, 11, 14] = true := by decide +kernel

private theorem base094 : checkBase [0, 4, 6, 13, 14] = true := by decide +kernel

private theorem base095 : checkBase [0, 4, 6, 15, 18] = true := by decide +kernel

theorem checked08 : ((fiveCatalogue.drop 84).take 12).all checkBase = true := by
  change [[0, 4, 5, 7, 13], [0, 4, 5, 7, 15], [0, 4, 5, 12, 14], [0, 4, 6, 7, 9], [0, 4, 6, 7, 18], [0, 4, 6, 9, 10], [0, 4, 6, 9, 16], [0, 4, 6, 10, 11], [0, 4, 6, 10, 13], [0, 4, 6, 11, 14], [0, 4, 6, 13, 14], [0, 4, 6, 15, 18]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base084, base085, base086, base087, base088, base089, base090, base091, base092, base093, base094, base095, Bool.true_and]

end Reflection019.Extension
