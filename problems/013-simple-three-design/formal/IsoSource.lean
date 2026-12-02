import HalvingIsomorphism
import ExhaustRows
namespace Design16.Halving
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

def publishedA : OrbitRow := ⟨33341,[33341, 16702, 10439, 5323, 10451, 5347, 33404, 16828, 15746, 15937, 50984, 51988, 54056, 58132, 31874, 48193, 2731, 1367, 2734, 1373, 41146, 20597, 41194, 20693, 43786, 22277, 44554, 23813, 47776, 30032, 60064, 54608, 17803, 35399, 5422, 10781, 21688, 43124, 20962, 41681, 35653, 18314, 11797, 7466, 47188, 29864, 57937, 53666, 42307, 23171, 42268, 23084, 23092, 42296, 23233, 42434, 17317, 33626, 7333, 11354, 13402, 14501, 49498, 49829, 37221, 25242, 25749, 39018, 6486, 9897, 18009, 35238, 26001, 39522, 38244, 27288, 22041, 43302, 22854, 42633],0⟩
def publishedB : OrbitRow := ⟨33847,[33847, 18491, 8653, 4814, 18547, 33971, 4828, 8684, 14212, 15176, 52513, 52754, 29512, 45956, 56338, 60449, 2921, 1942, 3734, 3433, 45206, 28777, 57449, 53398, 26891, 38407, 38414, 26893, 38576, 26992, 27104, 38608, 49295, 49231, 12335, 12319, 3320, 3316, 1010, 1009, 36800, 20416, 12080, 7984, 63500, 62476, 61955, 61699, 10019, 6931, 36236, 20044, 29234, 45361, 55496, 58564, 8999, 4891, 35981, 19534, 12914, 12721, 51416, 50404, 37321, 25286, 25654, 38969, 6556, 9836, 18019, 35219, 51601, 50786, 13924, 14744, 39961, 27686, 25414, 37769],0⟩
theorem validPublishedA : ValidRow [] publishedA := by unfold ValidRow; decide +kernel
theorem validPublishedB : ValidRow [] publishedB := by unfold ValidRow; decide +kernel

def rowAt (i : Fin 143) : OrbitRow := rows[i.val]?.getD ⟨0,[],0⟩

private theorem rows_card : rows.length = 143 := by decide +kernel

theorem validAt (i : Fin 143) : ValidRow testMasks (rowAt i) := by
  have hi : i.val < rows.length := by rw [rows_card]; exact i.isLt
  apply verifiedRows
  simp [rowAt,hi]

end Design16.Halving
