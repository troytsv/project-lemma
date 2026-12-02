import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits07 : List Mask := [7, 19, 259, 1027, 4099, 32771, 133, 1029, 4101, 16389, 265, 521, 1033, 2057, 16393, 81, 2065, 32785, 97, 161, 545, 4129, 8225, 32801, 321, 2113, 1281, 1537, 36865]
private def movesA07 : List Nat := [446, 637, 1259, 2263, 4331, 8407, 16574, 32893, 48641, 32002, 60164, 55048, 60176, 55072, 48704, 32128, 36618, 20229, 12042, 7941, 63648, 62544, 62112, 61776, 2703, 1359, 2607, 1311, 41208, 20724, 41202, 20721, 49634, 49873, 13496, 14452, 7214, 11293, 17291, 33607, 58049, 53698, 47156, 29752, 11804, 7468, 35651, 18307, 42284, 23068, 42371, 23107, 23234, 42433, 23096, 42292, 11429, 7258, 33701, 17242, 49754, 49573, 14426, 13477, 37482, 24981, 26778, 37989, 10662, 5721, 34473, 18774, 27282, 38241, 39528, 26004, 42537, 22806, 43398, 22089]
private def movesB07 : List Nat := [2008, 3044, 3442, 3761, 28813, 45134, 53287, 57371, 55303, 58379, 29197, 45326, 36208, 20144, 10192, 7136, 36038, 19657, 9017, 4918, 51308, 50332, 12947, 12643, 50828, 51532, 14627, 13843, 27848, 40132, 37682, 25393, 18276, 35736, 7569, 11874, 29766, 47241, 53529, 57894, 25671, 39051, 37149, 25134, 18036, 35256, 6609, 9954, 41676, 20940, 43059, 21555, 10956, 5580, 35379, 17715, 52386, 52305, 13224, 13140, 52266, 52245, 13194, 13125, 5798, 10585, 18857, 34390, 24938, 37525, 38042, 26725, 42518, 22825, 43337, 22150, 27233, 38290, 39572, 25960]

private theorem unique07 : bits07.Nodup := by decide +kernel
private theorem coversA07 : ∀ jt : Fin 5 × Point, rawMove jt 446 = moveAt movesA07 jt := by
  decide +kernel
private theorem coversB07 : ∀ jt : Fin 5 × Point, rawMove jt 2008 = moveAt movesB07 jt := by
  decide +kernel
private theorem first07 : ∀ jt : Fin 5 × Point, countMasks bits07.toFinset (rawMove jt 446) % 2 = 0 :=
  certifiedOrbitParity bits07 unique07 446 movesA07 (by decide) coversA07 (by decide +kernel)
private theorem second07 : ∀ jt : Fin 5 × Point, countMasks bits07.toFinset (rawMove jt 2008) % 2 = 0 :=
  certifiedOrbitParity bits07 unique07 2008 movesB07 (by decide) coversB07 (by decide +kernel)

theorem noHalf7 (candidate : Family) (h : candidate ⊆ hostOf 446 2008) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 446 2008) (decode bits07.toFinset)
    (decodedTriples bits07 (by decide +kernel))
  · rw [decodedSize bits07 unique07]
    decide
  · exact rawHostParity bits07.toFinset 446 2008 first07 second07
  · exact h

end Design16.Halving
