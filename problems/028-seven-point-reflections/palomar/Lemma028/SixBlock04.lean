module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base036 : checkBase [0, 2, 3, 9, 12] = true := by decide +kernel

private theorem base037 : checkBase [0, 2, 3, 10, 14] = true := by decide +kernel

private theorem base038 : checkBase [0, 2, 3, 12, 18] = true := by decide +kernel

private theorem base039 : checkBase [0, 2, 5, 6, 9] = true := by decide +kernel

private theorem base040 : checkBase [0, 2, 5, 6, 11] = true := by decide +kernel

private theorem base041 : checkBase [0, 2, 5, 6, 13] = true := by decide +kernel

private theorem base042 : checkBase [0, 2, 5, 6, 14] = true := by decide +kernel

private theorem base043 : checkBase [0, 2, 5, 6, 15] = true := by decide +kernel

private theorem base044 : checkBase [0, 2, 5, 6, 16] = true := by decide +kernel

private theorem base045 : checkBase [0, 2, 5, 6, 17] = true := by decide +kernel

private theorem base046 : checkBase [0, 2, 5, 6, 18] = true := by decide +kernel

private theorem base047 : checkBase [0, 2, 5, 11, 12] = true := by decide +kernel

theorem checked04 : ((fiveCatalogue.drop 36).take 12).all checkBase = true := by
  change [[0, 2, 3, 9, 12], [0, 2, 3, 10, 14], [0, 2, 3, 12, 18], [0, 2, 5, 6, 9], [0, 2, 5, 6, 11], [0, 2, 5, 6, 13], [0, 2, 5, 6, 14], [0, 2, 5, 6, 15], [0, 2, 5, 6, 16], [0, 2, 5, 6, 17], [0, 2, 5, 6, 18], [0, 2, 5, 11, 12]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base036, base037, base038, base039, base040, base041, base042, base043, base044, base045, base046, base047, Bool.true_and]

end Reflection019.Extension
