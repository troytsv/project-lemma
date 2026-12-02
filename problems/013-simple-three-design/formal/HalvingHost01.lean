import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits01 : List Mask := [19, 67, 515, 2051, 4099, 16387, 32771, 13, 133, 16389, 32773, 265, 521, 4105, 16393, 32777, 49, 81, 145, 273, 16401, 545, 4129, 2113, 4161, 385, 4353]
private def movesA01 : List Nat := [1009, 1010, 3316, 3320, 12319, 12335, 49231, 49295, 61699, 61955, 62476, 63500, 7984, 12080, 20416, 36800, 35981, 19534, 8999, 4891, 51416, 50404, 12914, 12721, 36236, 20044, 10019, 6931, 55496, 58564, 29234, 45361, 18019, 35219, 6556, 9836, 25654, 38969, 37321, 25286, 25414, 37769, 39961, 27686, 13924, 14744, 51601, 50786, 8653, 4814, 33847, 18491, 4828, 8684, 18547, 33971, 52513, 52754, 14212, 15176, 56338, 60449, 29512, 45956, 38407, 26891, 26893, 38414, 26992, 38576, 38608, 27104, 1942, 2921, 3433, 3734, 28777, 45206, 53398, 57449]
private def movesB01 : List Nat := [1367, 2731, 1373, 2734, 20597, 41146, 20693, 41194, 22277, 43786, 23813, 44554, 30032, 47776, 54608, 60064, 35653, 18314, 11797, 7466, 47188, 29864, 57937, 53666, 17803, 35399, 5422, 10781, 21688, 43124, 20962, 41681, 49829, 49498, 14501, 13402, 11354, 7333, 33626, 17317, 42434, 23233, 42296, 23092, 23084, 42268, 23171, 42307, 9897, 6486, 35238, 18009, 25242, 37221, 39018, 25749, 43302, 22041, 42633, 22854, 39522, 26001, 27288, 38244, 5323, 10439, 16702, 33341, 16828, 33404, 5347, 10451, 51988, 50984, 15937, 15746, 48193, 31874, 58132, 54056]

private theorem unique01 : bits01.Nodup := by decide +kernel
private theorem coversA01 : ∀ jt : Fin 5 × Point, rawMove jt 1009 = moveAt movesA01 jt := by
  decide +kernel
private theorem coversB01 : ∀ jt : Fin 5 × Point, rawMove jt 1367 = moveAt movesB01 jt := by
  decide +kernel
private theorem first01 : ∀ jt : Fin 5 × Point, countMasks bits01.toFinset (rawMove jt 1009) % 2 = 0 :=
  certifiedOrbitParity bits01 unique01 1009 movesA01 (by decide) coversA01 (by decide +kernel)
private theorem second01 : ∀ jt : Fin 5 × Point, countMasks bits01.toFinset (rawMove jt 1367) % 2 = 0 :=
  certifiedOrbitParity bits01 unique01 1367 movesB01 (by decide) coversB01 (by decide +kernel)

theorem noHalf1 (candidate : Family) (h : candidate ⊆ hostOf 1009 1367) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 1009 1367) (decode bits01.toFinset)
    (decodedTriples bits01 (by decide +kernel))
  · rw [decodedSize bits01 unique01]
    decide
  · exact rawHostParity bits01.toFinset 1009 1367 first01 second01
  · exact h

end Design16.Halving
