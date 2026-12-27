import Eight29Piece
import Eight29Library
import Eight29Sheet220
namespace Eight29.Proof
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run222_20 : piece library 222 L222 1508341 1573052=true := by decide +kernel
theorem run222_21 : piece library 222 L222 1573052 1703953=true := by decide +kernel
theorem run222_22 : piece library 222 L222 1703953 3801088=true := by decide +kernel
end Eight29.Proof
