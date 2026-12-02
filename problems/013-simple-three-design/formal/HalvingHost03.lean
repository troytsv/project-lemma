import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits03 : List Mask := [7, 131, 515, 32771, 69, 133, 261, 4101, 16389, 25, 41, 137, 265, 521, 4105, 273, 529, 4113, 8209, 16401, 32785, 97, 289, 16417, 32801, 321, 577, 2113, 16641]
private def movesA03 : List Nat := [1009, 1010, 3316, 3320, 12319, 12335, 49231, 49295, 61699, 61955, 62476, 63500, 7984, 12080, 20416, 36800, 35981, 19534, 8999, 4891, 51416, 50404, 12914, 12721, 36236, 20044, 10019, 6931, 55496, 58564, 29234, 45361, 18019, 35219, 6556, 9836, 25654, 38969, 37321, 25286, 25414, 37769, 39961, 27686, 13924, 14744, 51601, 50786, 8653, 4814, 33847, 18491, 4828, 8684, 18547, 33971, 52513, 52754, 14212, 15176, 56338, 60449, 29512, 45956, 38407, 26891, 26893, 38414, 26992, 38576, 38608, 27104, 1942, 2921, 3433, 3734, 28777, 45206, 53398, 57449]
private def movesB03 : List Nat := [1371, 2727, 1374, 2733, 20661, 41082, 20709, 41178, 23301, 42762, 24069, 44298, 46416, 31392, 58704, 55968, 35143, 18059, 9757, 6446, 39028, 25784, 25297, 37346, 18313, 35654, 7462, 11801, 29848, 47204, 53602, 58001, 49957, 49946, 15493, 15434, 15442, 15521, 50008, 50084, 9667, 6851, 34108, 19004, 21052, 41276, 22723, 42179, 41641, 20822, 43174, 21593, 10906, 5477, 35434, 17813, 43426, 22097, 42664, 22868, 39466, 25877, 27274, 38213, 5291, 10327, 16814, 33373, 16826, 33397, 5354, 10453, 43796, 22312, 44609, 23938, 47681, 30082, 59924, 54568]

private theorem unique03 : bits03.Nodup := by decide +kernel
private theorem coversA03 : ∀ jt : Fin 5 × Point, rawMove jt 1009 = moveAt movesA03 jt := by
  decide +kernel
private theorem coversB03 : ∀ jt : Fin 5 × Point, rawMove jt 1371 = moveAt movesB03 jt := by
  decide +kernel
private theorem first03 : ∀ jt : Fin 5 × Point, countMasks bits03.toFinset (rawMove jt 1009) % 2 = 0 :=
  certifiedOrbitParity bits03 unique03 1009 movesA03 (by decide) coversA03 (by decide +kernel)
private theorem second03 : ∀ jt : Fin 5 × Point, countMasks bits03.toFinset (rawMove jt 1371) % 2 = 0 :=
  certifiedOrbitParity bits03 unique03 1371 movesB03 (by decide) coversB03 (by decide +kernel)

theorem noHalf3 (candidate : Family) (h : candidate ⊆ hostOf 1009 1371) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 1009 1371) (decode bits03.toFinset)
    (decodedTriples bits03 (by decide +kernel))
  · rw [decodedSize bits03 unique03]
    decide
  · exact rawHostParity bits03.toFinset 1009 1371 first03 second03
  · exact h

end Design16.Halving
