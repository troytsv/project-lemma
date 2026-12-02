import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits06 : List Mask := [7, 259, 1027, 4099, 16387, 32771, 13, 21, 4101, 32773, 73, 137, 521, 4105, 32777, 81, 1041, 4113, 32785, 289, 2081, 16417, 32801, 193, 1089, 4161, 32897]
private def movesA06 : List Nat := [351, 687, 1119, 2223, 4341, 8442, 16629, 33018, 24321, 44802, 24324, 44808, 62736, 64032, 62784, 64128, 35591, 18187, 11789, 7438, 47216, 29872, 58064, 53728, 1931, 2887, 3374, 3613, 28856, 45172, 53474, 57553, 50081, 50002, 15524, 15448, 15386, 15397, 49994, 50053, 41411, 21187, 42044, 22588, 6716, 9532, 19139, 34243, 42153, 22614, 41382, 21081, 19098, 34149, 6762, 9621, 43428, 22104, 42657, 22866, 39498, 25989, 27162, 38181, 5227, 10391, 16798, 33389, 16822, 33401, 5353, 10454, 27412, 38696, 40513, 28034, 46657, 31106, 59668, 54824]
private def movesB06 : List Nat := [2008, 3044, 3442, 3761, 28813, 45134, 53287, 57371, 55303, 58379, 29197, 45326, 36208, 20144, 10192, 7136, 36038, 19657, 9017, 4918, 51308, 50332, 12947, 12643, 50828, 51532, 14627, 13843, 27848, 40132, 37682, 25393, 18276, 35736, 7569, 11874, 29766, 47241, 53529, 57894, 25671, 39051, 37149, 25134, 18036, 35256, 6609, 9954, 41676, 20940, 43059, 21555, 10956, 5580, 35379, 17715, 52386, 52305, 13224, 13140, 52266, 52245, 13194, 13125, 5798, 10585, 18857, 34390, 24938, 37525, 38042, 26725, 42518, 22825, 43337, 22150, 27233, 38290, 39572, 25960]

private theorem unique06 : bits06.Nodup := by decide +kernel
private theorem coversA06 : ∀ jt : Fin 5 × Point, rawMove jt 351 = moveAt movesA06 jt := by
  decide +kernel
private theorem coversB06 : ∀ jt : Fin 5 × Point, rawMove jt 2008 = moveAt movesB06 jt := by
  decide +kernel
private theorem first06 : ∀ jt : Fin 5 × Point, countMasks bits06.toFinset (rawMove jt 351) % 2 = 0 :=
  certifiedOrbitParity bits06 unique06 351 movesA06 (by decide) coversA06 (by decide +kernel)
private theorem second06 : ∀ jt : Fin 5 × Point, countMasks bits06.toFinset (rawMove jt 2008) % 2 = 0 :=
  certifiedOrbitParity bits06 unique06 2008 movesB06 (by decide) coversB06 (by decide +kernel)

theorem noHalf6 (candidate : Family) (h : candidate ⊆ hostOf 351 2008) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 351 2008) (decode bits06.toFinset)
    (decodedTriples bits06 (by decide +kernel))
  · rw [decodedSize bits06 unique06]
    decide
  · exact rawHostParity bits06.toFinset 351 2008 first06 second06
  · exact h

end Design16.Halving
