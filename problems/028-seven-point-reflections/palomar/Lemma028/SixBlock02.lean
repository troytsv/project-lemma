module

public import Lemma028.SixExtension
public import Lemma028.FiveData

@[expose] public section

namespace Reflection019.Extension

set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem base012 : checkBase [0, 1, 4, 6, 14] = true := by decide +kernel

private theorem base013 : checkBase [0, 1, 4, 6, 16] = true := by decide +kernel

private theorem base014 : checkBase [0, 1, 4, 6, 18] = true := by decide +kernel

private theorem base015 : checkBase [0, 1, 4, 9, 11] = true := by decide +kernel

private theorem base016 : checkBase [0, 1, 4, 10, 12] = true := by decide +kernel

private theorem base017 : checkBase [0, 1, 5, 6, 8] = true := by decide +kernel

private theorem base018 : checkBase [0, 1, 5, 7, 8] = true := by decide +kernel

private theorem base019 : checkBase [0, 1, 5, 7, 11] = true := by decide +kernel

private theorem base020 : checkBase [0, 1, 5, 7, 15] = true := by decide +kernel

private theorem base021 : checkBase [0, 1, 5, 7, 17] = true := by decide +kernel

private theorem base022 : checkBase [0, 1, 5, 11, 13] = true := by decide +kernel

private theorem base023 : checkBase [0, 1, 5, 13, 15] = true := by decide +kernel

theorem checked02 : ((fiveCatalogue.drop 12).take 12).all checkBase = true := by
  change [[0, 1, 4, 6, 14], [0, 1, 4, 6, 16], [0, 1, 4, 6, 18], [0, 1, 4, 9, 11], [0, 1, 4, 10, 12], [0, 1, 5, 6, 8], [0, 1, 5, 7, 8], [0, 1, 5, 7, 11], [0, 1, 5, 7, 15], [0, 1, 5, 7, 17], [0, 1, 5, 11, 13], [0, 1, 5, 13, 15]].all checkBase = true
  simp only [List.all_cons, List.all_nil, base012, base013, base014, base015, base016, base017, base018, base019, base020, base021, base022, base023, Bool.true_and]

end Reflection019.Extension
