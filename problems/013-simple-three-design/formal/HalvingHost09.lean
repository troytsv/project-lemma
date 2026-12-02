import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits09 : List Mask := [11, 19, 67, 515, 1027, 4099, 8195, 16387, 517, 4101, 8197, 16389, 137, 521, 16393, 145, 161, 193, 16449, 385, 1537]
private def movesA09 : List Nat := [499, 755, 1276, 2300, 4159, 8255, 16591, 32975, 62209, 62210, 64516, 64520, 16144, 16160, 53056, 53120, 36109, 19982, 9991, 6923, 55504, 58592, 29296, 45488, 3469, 3662, 1831, 2843, 53464, 57572, 28786, 45233, 49763, 49555, 14492, 13420, 11318, 7225, 33737, 17350, 25538, 37825, 39992, 27700, 13868, 14620, 51587, 50755, 8621, 4702, 33959, 18523, 4826, 8677, 18554, 33973, 44321, 24082, 42884, 23368, 55826, 58657, 31304, 46468, 38411, 26887, 26894, 38413, 27056, 38512, 38624, 27088, 2966, 1897, 3689, 3478, 45161, 28822, 57494, 53353]
private def movesB09 : List Nat := [4949, 9130, 19541, 36010, 12629, 12970, 50261, 51370, 21779, 43555, 21836, 43660, 21809, 43570, 21956, 43720, 35477, 17770, 10853, 5530, 43097, 21670, 41558, 20905, 38282, 27205, 25898, 39445, 22952, 42580, 22178, 43345, 20129, 36178, 7076, 10072, 58394, 55333, 45386, 29317, 41294, 21133, 42011, 22567, 6884, 9688, 19121, 34162, 25801, 39110, 37174, 25145, 18076, 35180, 6499, 9875, 51556, 50840, 13969, 14690, 40006, 27785, 25369, 37670, 13383, 14475, 49437, 49710, 17268, 33720, 7377, 11490, 18228, 35640, 7617, 11970, 29763, 47235, 53532, 57900]

private theorem unique09 : bits09.Nodup := by decide +kernel
private theorem coversA09 : ∀ jt : Fin 5 × Point, rawMove jt 499 = moveAt movesA09 jt := by
  decide +kernel
private theorem coversB09 : ∀ jt : Fin 5 × Point, rawMove jt 4949 = moveAt movesB09 jt := by
  decide +kernel
private theorem first09 : ∀ jt : Fin 5 × Point, countMasks bits09.toFinset (rawMove jt 499) % 2 = 0 :=
  certifiedOrbitParity bits09 unique09 499 movesA09 (by decide) coversA09 (by decide +kernel)
private theorem second09 : ∀ jt : Fin 5 × Point, countMasks bits09.toFinset (rawMove jt 4949) % 2 = 0 :=
  certifiedOrbitParity bits09 unique09 4949 movesB09 (by decide) coversB09 (by decide +kernel)

theorem noHalf9 (candidate : Family) (h : candidate ⊆ hostOf 499 4949) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 499 4949) (decode bits09.toFinset)
    (decodedTriples bits09 (by decide +kernel))
  · rw [decodedSize bits09 unique09]
    decide
  · exact rawHostParity bits09.toFinset 499 4949 first09 second09
  · exact h

end Design16.Halving
