import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits05 : List Mask := [259, 4099, 8195, 32771, 13, 21, 133, 517, 2053, 73, 137, 265, 1033, 2057, 81, 273, 529, 2065, 97, 289, 545, 2081, 8225, 32801, 321, 2113, 385]
private def movesA05 : List Nat := [446, 637, 1259, 2263, 4331, 8407, 16574, 32893, 48641, 32002, 60164, 55048, 60176, 55072, 48704, 32128, 36618, 20229, 12042, 7941, 63648, 62544, 62112, 61776, 2703, 1359, 2607, 1311, 41208, 20724, 41202, 20721, 49634, 49873, 13496, 14452, 7214, 11293, 17291, 33607, 58049, 53698, 47156, 29752, 11804, 7468, 35651, 18307, 42284, 23068, 42371, 23107, 23234, 42433, 23096, 42292, 11429, 7258, 33701, 17242, 49754, 49573, 14426, 13477, 37482, 24981, 26778, 37989, 10662, 5721, 34473, 18774, 27282, 38241, 39528, 26004, 42537, 22806, 43398, 22089]
private def movesB05 : List Nat := [1908, 3000, 3537, 3810, 28743, 45195, 53277, 57390, 29703, 47115, 53517, 57870, 18288, 35760, 7632, 12000, 35532, 17868, 10803, 5427, 43212, 21708, 41523, 20787, 52362, 52293, 13098, 13077, 52392, 52308, 13218, 13137, 18086, 35161, 6569, 9814, 25706, 39061, 37274, 25189, 42566, 22921, 43289, 22054, 27236, 38296, 39569, 25954, 10184, 7108, 36146, 20017, 29324, 45388, 55331, 58387, 51239, 50203, 12941, 12622, 35954, 19633, 9176, 5092, 38086, 26825, 24889, 37430, 18796, 34460, 5779, 10595, 50836, 51560, 14689, 13970, 27721, 40070, 37654, 25385]

private theorem unique05 : bits05.Nodup := by decide +kernel
private theorem coversA05 : ∀ jt : Fin 5 × Point, rawMove jt 446 = moveAt movesA05 jt := by
  decide +kernel
private theorem coversB05 : ∀ jt : Fin 5 × Point, rawMove jt 1908 = moveAt movesB05 jt := by
  decide +kernel
private theorem first05 : ∀ jt : Fin 5 × Point, countMasks bits05.toFinset (rawMove jt 446) % 2 = 0 :=
  certifiedOrbitParity bits05 unique05 446 movesA05 (by decide) coversA05 (by decide +kernel)
private theorem second05 : ∀ jt : Fin 5 × Point, countMasks bits05.toFinset (rawMove jt 1908) % 2 = 0 :=
  certifiedOrbitParity bits05 unique05 1908 movesB05 (by decide) coversB05 (by decide +kernel)

theorem noHalf5 (candidate : Family) (h : candidate ⊆ hostOf 446 1908) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 446 1908) (decode bits05.toFinset)
    (decodedTriples bits05 (by decide +kernel))
  · rw [decodedSize bits05 unique05]
    decide
  · exact rawHostParity bits05.toFinset 446 1908 first05 second05
  · exact h

end Design16.Halving
