import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits10 : List Mask := [19, 4099, 8195, 21, 69, 517, 16389, 32773, 41, 8201, 16393, 81, 529, 1041, 2065, 16401, 97, 289, 545, 1057, 2081, 8225, 16417, 32801, 321, 8257, 16449, 385, 769]
private def movesA10 : List Nat := [493, 734, 1207, 2171, 4318, 8429, 16507, 32951, 60673, 56834, 46852, 31496, 56848, 60704, 31552, 46976, 34319, 18703, 10511, 5647, 26864, 38128, 37616, 25072, 3974, 3913, 3881, 3862, 61544, 61588, 61586, 61537, 995, 979, 3260, 3196, 12350, 12349, 49355, 49351, 58115, 54019, 48140, 31756, 15920, 15664, 52160, 51136, 34189, 19022, 9511, 6683, 22744, 42212, 21106, 41393, 36229, 20042, 10021, 6938, 55384, 58532, 29266, 45473, 34403, 18835, 10652, 5740, 26678, 37945, 37577, 25030, 25478, 37705, 39977, 27670, 13928, 14740, 51602, 50785]
private def movesB10 : List Nat := [5034, 9045, 19626, 35925, 12714, 12885, 50346, 51285, 43539, 21795, 43596, 21900, 43569, 21810, 43716, 21960, 34202, 19045, 9578, 6805, 22697, 42070, 21158, 41305, 39557, 25930, 27173, 38170, 43352, 22180, 42578, 22945, 36194, 20113, 10136, 7012, 55334, 58393, 29321, 45382, 25229, 37198, 38951, 25627, 9944, 6628, 35186, 18097, 49516, 49820, 13459, 14435, 7366, 11465, 17209, 33590, 27841, 40130, 37684, 25400, 50716, 51500, 14659, 13955, 41518, 20765, 43147, 21575, 10978, 5585, 35512, 17780, 11938, 7505, 35752, 18260, 57898, 53525, 47242, 29765]

private theorem unique10 : bits10.Nodup := by decide +kernel
private theorem coversA10 : ∀ jt : Fin 5 × Point, rawMove jt 493 = moveAt movesA10 jt := by
  decide +kernel
private theorem coversB10 : ∀ jt : Fin 5 × Point, rawMove jt 5034 = moveAt movesB10 jt := by
  decide +kernel
private theorem first10 : ∀ jt : Fin 5 × Point, countMasks bits10.toFinset (rawMove jt 493) % 2 = 0 :=
  certifiedOrbitParity bits10 unique10 493 movesA10 (by decide) coversA10 (by decide +kernel)
private theorem second10 : ∀ jt : Fin 5 × Point, countMasks bits10.toFinset (rawMove jt 5034) % 2 = 0 :=
  certifiedOrbitParity bits10 unique10 5034 movesB10 (by decide) coversB10 (by decide +kernel)

theorem noHalf10 (candidate : Family) (h : candidate ⊆ hostOf 493 5034) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 493 5034) (decode bits10.toFinset)
    (decodedTriples bits10 (by decide +kernel))
  · rw [decodedSize bits10 unique10]
    decide
  · exact rawHostParity bits10.toFinset 493 5034 first10 second10
  · exact h

end Design16.Halving
