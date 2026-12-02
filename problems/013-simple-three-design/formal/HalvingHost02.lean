import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits02 : List Mask := [7, 11, 67, 259, 32771, 21, 37, 69, 517, 521, 4105, 8201, 16393, 529, 4113, 32785, 97, 1057, 2081, 4129, 8225, 32801, 1089, 2113, 8257, 16641, 1537]
private def movesA02 : List Nat := [883, 947, 3292, 3308, 12343, 12347, 49357, 49358, 29443, 45827, 56332, 60428, 14128, 15152, 52672, 52928, 35213, 17998, 9767, 6427, 39128, 25828, 25202, 37297, 36233, 20038, 10022, 6937, 55448, 58468, 29282, 45457, 50723, 51475, 14732, 13900, 27698, 39985, 37832, 25540, 9158, 5065, 35897, 19510, 12908, 12700, 51347, 50275, 8681, 4822, 33974, 18553, 4766, 8557, 18539, 33943, 59681, 54802, 46724, 31048, 40466, 27937, 27464, 38788, 37903, 26639, 24847, 37391, 18928, 34544, 5872, 10736, 3988, 3944, 3937, 3986, 61513, 61574, 61462, 61481]
private def movesB02 : List Nat := [1371, 2727, 1374, 2733, 20661, 41082, 20709, 41178, 23301, 42762, 24069, 44298, 46416, 31392, 58704, 55968, 35143, 18059, 9757, 6446, 39028, 25784, 25297, 37346, 18313, 35654, 7462, 11801, 29848, 47204, 53602, 58001, 49957, 49946, 15493, 15434, 15442, 15521, 50008, 50084, 9667, 6851, 34108, 19004, 21052, 41276, 22723, 42179, 41641, 20822, 43174, 21593, 10906, 5477, 35434, 17813, 43426, 22097, 42664, 22868, 39466, 25877, 27274, 38213, 5291, 10327, 16814, 33373, 16826, 33397, 5354, 10453, 43796, 22312, 44609, 23938, 47681, 30082, 59924, 54568]

private theorem unique02 : bits02.Nodup := by decide +kernel
private theorem coversA02 : ∀ jt : Fin 5 × Point, rawMove jt 883 = moveAt movesA02 jt := by
  decide +kernel
private theorem coversB02 : ∀ jt : Fin 5 × Point, rawMove jt 1371 = moveAt movesB02 jt := by
  decide +kernel
private theorem first02 : ∀ jt : Fin 5 × Point, countMasks bits02.toFinset (rawMove jt 883) % 2 = 0 :=
  certifiedOrbitParity bits02 unique02 883 movesA02 (by decide) coversA02 (by decide +kernel)
private theorem second02 : ∀ jt : Fin 5 × Point, countMasks bits02.toFinset (rawMove jt 1371) % 2 = 0 :=
  certifiedOrbitParity bits02 unique02 1371 movesB02 (by decide) coversB02 (by decide +kernel)

theorem noHalf2 (candidate : Family) (h : candidate ⊆ hostOf 883 1371) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 883 1371) (decode bits02.toFinset)
    (decodedTriples bits02 (by decide +kernel))
  · rw [decodedSize bits02 unique02]
    decide
  · exact rawHostParity bits02.toFinset 883 1371 first02 second02
  · exact h

end Design16.Halving
