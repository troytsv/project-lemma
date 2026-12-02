import HalvingMasks

namespace Design16.Halving
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def bits00 : List Mask := [7, 11, 19, 35, 67, 131, 1027, 16387, 13, 21, 133, 1029, 8197, 25, 73, 265, 8201, 32777, 49, 145, 273, 2065, 16401, 97, 289, 545, 1089, 8257, 16641]
private def movesA00 : List Nat := [883, 947, 3292, 3308, 12343, 12347, 49357, 49358, 29443, 45827, 56332, 60428, 14128, 15152, 52672, 52928, 35213, 17998, 9767, 6427, 39128, 25828, 25202, 37297, 36233, 20038, 10022, 6937, 55448, 58468, 29282, 45457, 50723, 51475, 14732, 13900, 27698, 39985, 37832, 25540, 9158, 5065, 35897, 19510, 12908, 12700, 51347, 50275, 8681, 4822, 33974, 18553, 4766, 8557, 18539, 33943, 59681, 54802, 46724, 31048, 40466, 27937, 27464, 38788, 37903, 26639, 24847, 37391, 18928, 34544, 5872, 10736, 3988, 3944, 3937, 3986, 61513, 61574, 61462, 61481]
private def movesB00 : List Nat := [1367, 2731, 1373, 2734, 20597, 41146, 20693, 41194, 22277, 43786, 23813, 44554, 30032, 47776, 54608, 60064, 35653, 18314, 11797, 7466, 47188, 29864, 57937, 53666, 17803, 35399, 5422, 10781, 21688, 43124, 20962, 41681, 49829, 49498, 14501, 13402, 11354, 7333, 33626, 17317, 42434, 23233, 42296, 23092, 23084, 42268, 23171, 42307, 9897, 6486, 35238, 18009, 25242, 37221, 39018, 25749, 43302, 22041, 42633, 22854, 39522, 26001, 27288, 38244, 5323, 10439, 16702, 33341, 16828, 33404, 5347, 10451, 51988, 50984, 15937, 15746, 48193, 31874, 58132, 54056]

private theorem unique00 : bits00.Nodup := by decide +kernel
private theorem coversA00 : ∀ jt : Fin 5 × Point, rawMove jt 883 = moveAt movesA00 jt := by
  decide +kernel
private theorem coversB00 : ∀ jt : Fin 5 × Point, rawMove jt 1367 = moveAt movesB00 jt := by
  decide +kernel
private theorem first00 : ∀ jt : Fin 5 × Point, countMasks bits00.toFinset (rawMove jt 883) % 2 = 0 :=
  certifiedOrbitParity bits00 unique00 883 movesA00 (by decide) coversA00 (by decide +kernel)
private theorem second00 : ∀ jt : Fin 5 × Point, countMasks bits00.toFinset (rawMove jt 1367) % 2 = 0 :=
  certifiedOrbitParity bits00 unique00 1367 movesB00 (by decide) coversB00 (by decide +kernel)

theorem noHalf0 (candidate : Family) (h : candidate ⊆ hostOf 883 1367) :
    ¬ (∀ t : Block, t.card = 3 → countAcross candidate t = 5) := by
  apply parity_obstruction (hostOf 883 1367) (decode bits00.toFinset)
    (decodedTriples bits00 (by decide +kernel))
  · rw [decodedSize bits00 unique00]
    decide
  · exact rawHostParity bits00.toFinset 883 1367 first00 second00
  · exact h

end Design16.Halving
