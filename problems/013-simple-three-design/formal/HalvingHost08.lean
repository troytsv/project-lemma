import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits08 : List Mask := [11, 19, 515, 2051, 32771, 21, 69, 261, 4101, 25, 41, 265, 1033, 81, 145, 529, 16401, 32785, 1057, 32801, 321, 577, 32833, 385, 16513]
private def movesA08 : List Nat := [493, 734, 1207, 2171, 4318, 8429, 16507, 32951, 60673, 56834, 46852, 31496, 56848, 60704, 31552, 46976, 34319, 18703, 10511, 5647, 26864, 38128, 37616, 25072, 3974, 3913, 3881, 3862, 61544, 61588, 61586, 61537, 995, 979, 3260, 3196, 12350, 12349, 49355, 49351, 58115, 54019, 48140, 31756, 15920, 15664, 52160, 51136, 34189, 19022, 9511, 6683, 22744, 42212, 21106, 41393, 36229, 20042, 10021, 6938, 55384, 58532, 29266, 45473, 34403, 18835, 10652, 5740, 26678, 37945, 37577, 25030, 25478, 37705, 39977, 27670, 13928, 14740, 51602, 50785]
private def movesB08 : List Nat := [4949, 9130, 19541, 36010, 12629, 12970, 50261, 51370, 21779, 43555, 21836, 43660, 21809, 43570, 21956, 43720, 35477, 17770, 10853, 5530, 43097, 21670, 41558, 20905, 38282, 27205, 25898, 39445, 22952, 42580, 22178, 43345, 20129, 36178, 7076, 10072, 58394, 55333, 45386, 29317, 41294, 21133, 42011, 22567, 6884, 9688, 19121, 34162, 25801, 39110, 37174, 25145, 18076, 35180, 6499, 9875, 51556, 50840, 13969, 14690, 40006, 27785, 25369, 37670, 13383, 14475, 49437, 49710, 17268, 33720, 7377, 11490, 18228, 35640, 7617, 11970, 29763, 47235, 53532, 57900]

private theorem unique08 : bits08.Nodup := by decide +kernel
private theorem coversA08 : ∀ jt : Fin 5 × Point, rawMove jt 493 = moveAt movesA08 jt := by
  decide +kernel
private theorem coversB08 : ∀ jt : Fin 5 × Point, rawMove jt 4949 = moveAt movesB08 jt := by
  decide +kernel
private theorem first08 : ∀ jt : Fin 5 × Point, countMasks bits08.toFinset (rawMove jt 493) % 2 = 0 :=
  certifiedOrbitParity bits08 unique08 493 movesA08 (by decide) coversA08 (by decide +kernel)
private theorem second08 : ∀ jt : Fin 5 × Point, countMasks bits08.toFinset (rawMove jt 4949) % 2 = 0 :=
  certifiedOrbitParity bits08 unique08 4949 movesB08 (by decide) coversB08 (by decide +kernel)

theorem noHalf8 (candidate : Family) (h : candidate ⊆ hostOf 493 4949) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 493 4949) (decode bits08.toFinset)
    (decodedTriples bits08 (by decide +kernel))
  · rw [decodedSize bits08 unique08]
    decide
  · exact rawHostParity bits08.toFinset 493 4949 first08 second08
  · exact h

end Design16.Halving
