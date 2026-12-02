import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits11 : List Mask := [35, 131, 259, 2051, 4099, 16387, 21, 69, 133, 1029, 2053, 25, 73, 521, 2057, 4105, 32777, 81, 145, 529, 4113, 1057, 2081, 8225, 16417, 32801, 193, 1089, 4161]
private def movesA11 : List Nat := [499, 755, 1276, 2300, 4159, 8255, 16591, 32975, 62209, 62210, 64516, 64520, 16144, 16160, 53056, 53120, 36109, 19982, 9991, 6923, 55504, 58592, 29296, 45488, 3469, 3662, 1831, 2843, 53464, 57572, 28786, 45233, 49763, 49555, 14492, 13420, 11318, 7225, 33737, 17350, 25538, 37825, 39992, 27700, 13868, 14620, 51587, 50755, 8621, 4702, 33959, 18523, 4826, 8677, 18554, 33973, 44321, 24082, 42884, 23368, 55826, 58657, 31304, 46468, 38411, 26887, 26894, 38413, 27056, 38512, 38624, 27088, 2966, 1897, 3689, 3478, 45161, 28822, 57494, 53353]
private def movesB11 : List Nat := [5034, 9045, 19626, 35925, 12714, 12885, 50346, 51285, 43539, 21795, 43596, 21900, 43569, 21810, 43716, 21960, 34202, 19045, 9578, 6805, 22697, 42070, 21158, 41305, 39557, 25930, 27173, 38170, 43352, 22180, 42578, 22945, 36194, 20113, 10136, 7012, 55334, 58393, 29321, 45382, 25229, 37198, 38951, 25627, 9944, 6628, 35186, 18097, 49516, 49820, 13459, 14435, 7366, 11465, 17209, 33590, 27841, 40130, 37684, 25400, 50716, 51500, 14659, 13955, 41518, 20765, 43147, 21575, 10978, 5585, 35512, 17780, 11938, 7505, 35752, 18260, 57898, 53525, 47242, 29765]

private theorem unique11 : bits11.Nodup := by decide +kernel
private theorem coversA11 : ∀ jt : Fin 5 × Point, rawMove jt 499 = moveAt movesA11 jt := by
  decide +kernel
private theorem coversB11 : ∀ jt : Fin 5 × Point, rawMove jt 5034 = moveAt movesB11 jt := by
  decide +kernel
private theorem first11 : ∀ jt : Fin 5 × Point, countMasks bits11.toFinset (rawMove jt 499) % 2 = 0 :=
  certifiedOrbitParity bits11 unique11 499 movesA11 (by decide) coversA11 (by decide +kernel)
private theorem second11 : ∀ jt : Fin 5 × Point, countMasks bits11.toFinset (rawMove jt 5034) % 2 = 0 :=
  certifiedOrbitParity bits11 unique11 5034 movesB11 (by decide) coversB11 (by decide +kernel)

theorem noHalf11 (candidate : Family) (h : candidate ⊆ hostOf 499 5034) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 499 5034) (decode bits11.toFinset)
    (decodedTriples bits11 (by decide +kernel))
  · rw [decodedSize bits11 unique11]
    decide
  · exact rawHostParity bits11.toFinset 499 5034 first11 second11
  · exact h

end Design16.Halving
