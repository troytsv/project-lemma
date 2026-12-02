import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits04 : List Mask := [11, 515, 1027, 4099, 8195, 32771, 13, 133, 16389, 32773, 25, 1033, 81, 1041, 161, 545, 4129, 8225, 32801, 1089, 2113, 8257, 33025]
private def movesA04 : List Nat := [351, 687, 1119, 2223, 4341, 8442, 16629, 33018, 24321, 44802, 24324, 44808, 62736, 64032, 62784, 64128, 35591, 18187, 11789, 7438, 47216, 29872, 58064, 53728, 1931, 2887, 3374, 3613, 28856, 45172, 53474, 57553, 50081, 50002, 15524, 15448, 15386, 15397, 49994, 50053, 41411, 21187, 42044, 22588, 6716, 9532, 19139, 34243, 42153, 22614, 41382, 21081, 19098, 34149, 6762, 9621, 43428, 22104, 42657, 22866, 39498, 25989, 27162, 38181, 5227, 10391, 16798, 33389, 16822, 33401, 5353, 10454, 27412, 38696, 40513, 28034, 46657, 31106, 59668, 54824]
private def movesB04 : List Nat := [1908, 3000, 3537, 3810, 28743, 45195, 53277, 57390, 29703, 47115, 53517, 57870, 18288, 35760, 7632, 12000, 35532, 17868, 10803, 5427, 43212, 21708, 41523, 20787, 52362, 52293, 13098, 13077, 52392, 52308, 13218, 13137, 18086, 35161, 6569, 9814, 25706, 39061, 37274, 25189, 42566, 22921, 43289, 22054, 27236, 38296, 39569, 25954, 10184, 7108, 36146, 20017, 29324, 45388, 55331, 58387, 51239, 50203, 12941, 12622, 35954, 19633, 9176, 5092, 38086, 26825, 24889, 37430, 18796, 34460, 5779, 10595, 50836, 51560, 14689, 13970, 27721, 40070, 37654, 25385]

private theorem unique04 : bits04.Nodup := by decide +kernel
private theorem coversA04 : ∀ jt : Fin 5 × Point, rawMove jt 351 = moveAt movesA04 jt := by
  decide +kernel
private theorem coversB04 : ∀ jt : Fin 5 × Point, rawMove jt 1908 = moveAt movesB04 jt := by
  decide +kernel
private theorem first04 : ∀ jt : Fin 5 × Point, countMasks bits04.toFinset (rawMove jt 351) % 2 = 0 :=
  certifiedOrbitParity bits04 unique04 351 movesA04 (by decide) coversA04 (by decide +kernel)
private theorem second04 : ∀ jt : Fin 5 × Point, countMasks bits04.toFinset (rawMove jt 1908) % 2 = 0 :=
  certifiedOrbitParity bits04 unique04 1908 movesB04 (by decide) coversB04 (by decide +kernel)

theorem noHalf4 (candidate : Family) (h : candidate ⊆ hostOf 351 1908) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 351 1908) (decode bits04.toFinset)
    (decodedTriples bits04 (by decide +kernel))
  · rw [decodedSize bits04 unique04]
    decide
  · exact rawHostParity bits04.toFinset 351 1908 first04 second04
  · exact h

end Design16.Halving
